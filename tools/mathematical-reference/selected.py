"""Extract the opted-in mathematical interface, using Rocq's byte ranges."""
import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import re
import tempfile
from urllib.parse import quote, unquote

import collect
import reference

TOKEN = re.compile(rb'\(\*|\*\)|"')
TAG = re.compile(rb'^\**\s*@math(?=\s|$)')
ORDER = re.compile(r'^\[(\d+\.\d+)\.(\d+)\](?:\s+|$)')
TARGET = re.compile(r'^=([\w.\']+)(?:\s+|$)')
HEAD = re.compile(r"^\s*(?:#\[[^\]]*\]\s*)*(?:(?:Local|Global|Polymorphic|Monomorphic)\s+)*"
                  r"(?:Structure|Prod\s+Inductive)\s+([\w']+)")


def markers(source):
    """Yield (byte offset of next token, cue). Ignore strings and inner tags."""
    mask = bytearray(source)
    pending = []
    depth = 0
    string = False
    for match in TOKEN.finditer(source):
        key = match[0]
        if key == b'"':  # A doubled quote toggles twice.
            string = not string
        elif not string:
            if key == b'(*':
                if not depth:
                    start = match.start()
                depth += 1
            elif depth:
                depth -= 1
                if depth:
                    continue
                end = match.end()
                body = source[start+2:end-2]
                mask[start:end] = b' ' * (end-start)
                tag = TAG.match(body)
                if tag:
                    pending.append((end, ' '.join(body[tag.end():].decode().split())))
    if depth or string:
        raise ValueError("Unterminated comment or string")
    entries = {}
    for end, cue in pending:
        at = re.compile(rb'\s*').match(mask, end).end()
        if at in entries or not cue or at == len(source):
            raise ValueError(f"Duplicate, empty or orphan @math ending at byte {end}")
        entries[at] = cue
    return entries


def entry(page, sentence, cue):
    order = ORDER.match(cue)
    group, rank = ('', 0)
    if order:
        group, rank = order[1], int(order[2])
        cue = cue[order.end():]
    target = TARGET.match(cue)
    candidates = [d for d in sentence.items if d.typ and d.kind not in ('not', 'abbrev')]
    if target:
        candidates = [d for d in candidates if ('.'+d.name).endswith('.'+target[1])]
        cue = cue[target.end():]
    elif len(candidates) > 1:
        # Only select the head of a single declaration generating auxiliaries.
        text = page.text(sentence)
        head = HEAD.search(text)
        if not head or re.search(r'\bwith\s+\w+\s*[:({]', text):
            raise ValueError(f"{page.path}:{page.line(sentence.a)}: use @math =Name cue")
        candidates = [d for d in candidates if d.short() == head[1]]
    if len(candidates) != 1 or not cue:
        raise ValueError(f"{page.path}:{page.line(sentence.a)}: empty or ambiguous @math "
                         f"{[d.name for d in candidates][:5]}")
    d = candidates[0]
    typ = reference.MARKED.sub(lambda m: m[2] or m[1], d.reading_type or d.typ)
    return group, rank, d, cue, typ


def select(pages):
    rows = []
    for page in pages:
        spans = {s.a: s for s in page.sentences}
        for offset, cue in markers(page.source).items():
            if offset not in spans:
                raise ValueError(f"{page.path}:{page.line(offset)}: no declaration here")
            row = entry(page, spans[offset], cue)
            d = row[2]
            if d.page != page.stem or d.line != page.line(offset):
                raise ValueError(f'Inconsistent generating sentence for {d.name}')
            rows.append(row)
    return rows


def code(text):
    fence = '`' * (1 + max(map(len, re.findall('`+', text)), default=0))
    pad = ' ' if text.startswith('`') or text.endswith('`') else ''
    return fence + pad + text + pad + fence


INDEX = '00_outline.md'
TOPICS = ('hott.md', 'category.md', 'algebra.md', 'number-theory.md',
          'numbers.md', 'analysis.md', 'topology.md', 'metrics.md')
DIRECTORY = 'docs/mathematical-reference/'
GUIDES = {
    '../../README.md': 'README.md',
    '../mathematical-reference.md': 'docs/mathematical-reference.md',
    '../general-topology.md': 'docs/general-topology.md',
    **{f'../number-systems/{name}.md': f'docs/number-systems/{name}.md'
       for name in ('README', 'Index', 'Moves', 'Algebra', 'Integers', 'Applications',
                    'Rationals', 'Complex', 'Quaternions', 'Norms', 'Cuts',
                    'Comparison', 'Locators', 'Roots', 'Completeness')},
    **{f'../general-topology/{name}.md': f'docs/general-topology/{name}.md'
       for name in ('declarations', 'operators', 'constructions', 'convergence',
                    'compactness', 'uniformity', 'functions', 'metrics')},
}
LINK = re.compile(r'\[([^\[\]\n]+)\]\(([^()\s]+)\)')
SLOT = re.compile(r'^@@ (\d+\.\d+)$', re.M)
ADDRESS = re.compile(r'\b(?:\w+://|file:|www\.)|(?<![\w.])(?:~|\.\.)?/[\w.-]+/', re.I)


def verify_revision(revision):
    """Bind the complete mathematical input to a commit reachable from HEAD."""
    if not re.fullmatch('[0-9a-f]{40}', revision):
        raise ValueError('Supply a full source commit ID')

    def git(*args):
        return collect.run(['git', '--no-replace-objects', *args], cwd=collect.ROOT)

    if git('rev-parse', '--verify', revision + '^{commit}').decode().strip() != revision:
        raise ValueError('Expected a commit, not a tag')
    git('merge-base', '--is-ancestor', revision, 'HEAD')
    scope = ('Foundation.v', 'Foundation', 'Mathematics')
    blobs = {}
    for record in git('ls-tree', '-rz', revision, '--', *scope).split(b'\0'):
        if not record.endswith(b'.v'):
            continue
        header, raw = record.split(b'\t', 1)
        mode, kind, oid = header.split()
        path = Path(os.fsdecode(raw))
        if mode not in (b'100644', b'100755') or kind != b'blob':
            raise ValueError(f'Expected ordinary source file: {path}')
        blobs[path] = oid
    tracked = git('ls-files', '-z', '--cached', '--others', '--exclude-standard',
                  '--', *scope).split(b'\0')
    paths = {Path(os.fsdecode(p)) for p in tracked if p.endswith(b'.v')}
    if Path('Foundation.v') not in paths or paths != blobs.keys():
        raise ValueError('Source inventory differs from the requested revision')
    # Check the index and HEAD as well as raw bytes, without Git clean filters.
    sources = ('Foundation.v', 'Foundation/*.v', 'Mathematics/*.v')
    git('diff', '--quiet', revision, 'HEAD', '--', *sources)
    git('diff', '--quiet', '--cached', revision, '--', *sources)
    for path in blobs:
        if (collect.ROOT / path).resolve() != collect.ROOT / path:
            raise ValueError(f'Indirect source: {path}')
    actual = git('hash-object', '--no-filters', '--', *blobs).splitlines()
    for path, oid in zip(blobs, actual, strict=True):
        if blobs[path] != oid:
            raise ValueError(f'Source bytes differ from the requested revision: {path}')
    return tuple(blobs)


def github_heading(title):
    """The field headings contain only words, spaces and simple punctuation."""
    return quote(re.sub(r'[^\w -]', '', title.lower()).replace(' ', '-'))


def local_file(path):
    if path.is_relative_to(Path.home()):
        return quote(str(Path('~') / path.relative_to(Path.home())))
    return path.as_uri()


def check_prose(text):
    """Allow inline mathematics, code and simple links resolved by the renderer."""
    prose = LINK.sub(r'\1', text)
    if ADDRESS.search(prose) or re.search(r'!\[|\[\[|\]\]|<!--|\\(?:href|url|html\w*)\b', text):
        raise ValueError('Unexpected address or markup in reference text')
    plain = re.sub(r'\$[^$\n]+\$', '', prose)
    if re.search(r'[\[\]<>$]|^---$|^\s*```', plain, re.M):
        raise ValueError('Unsupported Markdown or unbalanced formula')


class Links:
    """Use one set of template destinations for the two output modes."""

    def __init__(self, layouts, root, revision, local_links):
        self.root = root
        self.revision = revision
        self.layouts = layouts
        self.overrides = local_links.get('targets', {})
        self.lines = {}
        if revision and (local_links or root != collect.ROOT):
            raise ValueError('Local settings cannot be used for public pages')
        if revision:
            paths = collect.run(['git', 'ls-files', '-z', '--', 'Foundation.v', 'Foundation',
                                 'Mathematics', *GUIDES.values()], cwd=root)
            self.tracked = set(os.fsdecode(paths).split('\0'))

    def file(self, name):
        path = self.root / name
        if self.revision and name not in self.tracked:
            raise ValueError(f'Untracked link target: {name}')
        if not path.is_file() or path.resolve() != path:
            raise ValueError(f'Missing or indirect target: {name}')
        return path

    def source(self, name, line=None):
        if name != 'Foundation.v' and not re.fullmatch(
                r"(?:Foundation|Mathematics)/(?:[\w.' +-]+/)*[\w.' +-]+\.v", name):
            raise ValueError(f'Invalid mathematical source: {name}')
        path = self.file(name)
        if name not in self.lines:
            data = path.read_bytes()
            if self.root != collect.ROOT and data != (collect.ROOT / name).read_bytes():
                raise ValueError(f'Link target differs: {name}')
            self.lines[name] = len(data.splitlines())
        if line is not None and not 1 <= line <= self.lines[name]:
            raise ValueError(f'Invalid source line: {name}:{line}')
        if self.revision:
            return reference.source_url(self.revision, quote(name), line)
        return local_file(path) + (f'#L{line}' if line else '')

    def target(self, target, full=False):
        if target in self.overrides:
            return self.overrides[target]
        if target.startswith('@project/'):
            return self.source(target.removeprefix('@project/'))
        if target in GUIDES:
            name = GUIDES[target]
            path = self.file(name)
            return reference.source_url('main', quote(name)) if self.revision else local_file(path)
        page, sep, fragment = target.partition('#')
        if page not in self.layouts:
            raise ValueError(f'Unknown reference page: {page}')
        anchor = ''
        if sep:
            heading = unquote(fragment, errors='strict')
            titles = re.findall(r'^## (.+)$', self.layouts[page], re.M)
            slugs = [github_heading(t) for t in titles]
            if heading not in titles or slugs.count(github_heading(heading)) != 1:
                raise ValueError(f'Missing or ambiguous heading: {target}')
            anchor = '#' + (github_heading(heading) if self.revision else quote(heading))
        if full and page != INDEX:
            page = 'types-' + page
        if self.revision:
            return reference.source_url('main', DIRECTORY + page) + anchor
        return page + anchor

    def rewrite(self, text, full=False):
        if self.revision:
            check_prose(text)
        return LINK.sub(lambda m: f'[{m[1]}]({self.target(m[2], full)})', text)


def signature(name, typ):
    """Keep Rocq's line breaks and shield all notation from Markdown."""
    fence = '`' * max(3, 1 + max(map(len, re.findall('`+', typ)), default=0))
    body = '\n'.join('  ' + line.rstrip() if line.strip() else '' for line in typ.splitlines())
    return f'{fence}text\n{name} :\n{body}\n{fence}'


def render(rows, root, *, revision=None, local_links=None):
    layouts = {}
    for name in (INDEX, *TOPICS):
        template = collect.HERE / 'fields' / name
        if template.resolve() != template:
            raise ValueError(f'Indirect template: {name}')
        layouts[name] = template.read_text(encoding='utf-8')
    local_links = local_links or {}
    links = Links(layouts, root, revision, local_links)
    names = [d.name for _, _, d, _, _ in rows]
    if len(names) != len(set(names)):
        raise ValueError('Duplicate declaration')
    groups = defaultdict(list)
    for group, rank, d, cue, typ in sorted(rows, key=lambda r: (r[0], r[1], r[2].name)):
        local = d.name.removeprefix('HoTTM.' + d.page.replace('/', '.') + '.')
        parts = local.split('.')
        if not revision and len(parts) >= 2 and parts[-2] == parts[-1]:
            parts.pop()
        name = '.'.join(parts)
        if any(other != d.name and ('.'+other).endswith('.'+name) for other in names):
            name = d.name
        uri = links.source(d.page + '.v', d.line)
        link = f'[{code(name)}]({uri})'
        if revision:
            if not group or not reference.IDENT.fullmatch(d.name) or not typ.strip():
                raise ValueError(f'Expected a placed declaration with a type: {d.name}')
            if ADDRESS.search(typ) or re.search(r'[\x00-\x08\x0b-\x1f]', typ):
                raise ValueError(f'Unexpected address or printer markup: {d.name}')
            block = '\n\n' + signature(name, typ)
        else:
            block = '  \n' + code(name + ' : ' + typ.replace('\n', ' '))
        groups[group].append((link, cue, block))

    def entries(group, full):
        return '\n\n'.join(f'{link} {links.rewrite(cue, full)}' + (block if full else '')
                           for link, cue, block in groups[group])

    slots = [g for page in TOPICS for g in SLOT.findall(layouts[page])]
    if len(slots) != len(set(slots)) or SLOT.search(layouts[INDEX]):
        raise ValueError('Expected one slot per section on the topic pages')
    if unknown := set(groups) - set(slots) - {''}:
        raise ValueError(f'Unknown field sections: {unknown}')
    if revision and (empty := set(slots) - set(groups)):
        raise ValueError(f'Empty section slots: {sorted(empty)}')
    out = {INDEX: links.rewrite(layouts[INDEX])}
    for page in TOPICS:
        for full in (False, True):
            text = links.rewrite(layouts[page], full)
            switch = 'Brief outline' if full else 'Checked types'
            if revision:
                def section_nav(match):
                    target = links.target(page + '#' + quote(match[1]), not full)
                    return f'{match[0]} · [{switch}]({target})'
                text = re.sub(r'^## (.+)\n\n\[.+$', section_nav, text, flags=re.M)
            title, rest = SLOT.sub(lambda m: entries(m[1], full), text).split('\n', 1)
            if full:
                title += ' · Checked types'
            nav = f'[{switch}]({links.target(page, not full)})'
            result = title + '\n\n' + nav + '\n' + rest
            if revision:
                result += f'\n[All fields]({links.target(INDEX)}) · {nav}\n'
            out[('types-' if full else '') + page] = result
    if groups.get(''):
        out[INDEX] += '\n[Additional declarations](additional.md)\n'
        out['additional.md'] = ('# Additional declarations\n\n[All fields](00_outline.md)\n\n'
                                + entries('', True) + '\n')
    if local_links.get('footer'):
        out[INDEX] += '\n' + local_links['footer'] + '\n'
    return out


def modules():
    """Include newly added, untracked modules without following aliases."""
    paths = collect.run(["git", "ls-files", "--cached", "--others", "--exclude-standard",
                         "-z", "--", "Foundation", "Mathematics"])
    for name in paths.split(b"\0"):
        if name.endswith(b".v"):
            path = Path(os.fsdecode(name))
            if (collect.ROOT / path).resolve() == collect.ROOT / path:
                yield path


def check_build(paths):
    """Reject stale dependencies, including untagged modules."""
    build = Path(os.environ['DUNE_BUILD_DIR']) / 'default'
    for path in paths:
        src = collect.ROOT / path
        if (not (build/path.with_suffix('.vo')).is_file()
                or not (build/path).is_file()
                or (build/path).read_bytes() != src.read_bytes()):
            raise ValueError(f"Missing or stale build for {path}. Run make all.")


def generate(output, root, jobs, *, revision=None, local_links=None):
    if output.exists() or output.is_symlink():
        raise FileExistsError("Choose a fresh directory. Compare before replacing edited notes.")
    if revision is not None:
        if root != collect.ROOT or local_links is not None:
            raise ValueError('Choose either public or local navigation')
        paths = verify_revision(revision)
    else:
        paths = tuple(modules())
    index = {}
    count = 0
    for path in paths:
        tags = markers((collect.ROOT / path).read_bytes())
        if tags:
            index[str(path)] = 'HoTTM.' + '.'.join(path.with_suffix('').parts)
            count += len(tags)
    check_build(paths)
    with tempfile.TemporaryDirectory() as tmp:
        pages = reference.load_pages(collect.collect(index, Path(tmp), jobs))
        rows = select(pages)
        if {p.path: p.lib for p in pages} != index or len(rows) != count:
            raise ValueError('Incomplete extraction or changed annotations')
        files = render(rows, root, revision=revision, local_links=local_links)
    if revision:
        verify_revision(revision)
    output.mkdir(parents=True)
    for name, text in files.items():
        with (output / name).open("x", encoding="utf-8") as stream:
            stream.write(text)
    print(f"{len(rows)} declarations in {len(index)} files, {len(files)} pages")


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path, help="fresh staging directory")
    cli.add_argument("--public", metavar="COMMIT", help="generate web links at this source commit")
    cli.add_argument("--source-root", type=Path, help="matching checkout for local navigation")
    cli.add_argument("--local-links", type=Path, help="JSON overrides for local navigation")
    cli.add_argument("-j", type=int, default=3)
    args = cli.parse_args()
    if args.public is not None and (args.local_links or args.source_root):
        cli.error('--public cannot be combined with local options')
    local = None
    if args.local_links:
        if args.local_links.resolve().is_relative_to(collect.ROOT):
            cli.error('Keep local navigation settings outside the checkout')
        local = json.loads(args.local_links.read_text(encoding='utf-8'))
    generate(args.output, (args.source_root or collect.ROOT).resolve(), args.j,
             revision=args.public, local_links=local)
