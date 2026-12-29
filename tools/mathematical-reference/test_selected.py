"""Scanner and association regressions, independent of the large build."""
from pathlib import Path
import re
from types import SimpleNamespace
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
import reference
import selected


class Selection(unittest.TestCase):
    def test_forms(self):
        for opening in ['(*', '(**', '(****']:
            text = (opening + ' \n @math Two\n  limits. *) (* ignore *)\n'
                    '#[local] Local Definition x := 1.').encode()
            self.assertEqual(selected.markers(text), {text.index(b'#'): 'Two limits.'})

    def test_no_false_positives(self):
        text = (b'(** Chapter *) (* todo @math later *) (* @mathematics *) '
                b'(* outer (* @math inner *) *) "(* @math x *)" '
                b'(* "*)" *) "quoted ""(* @math y *)"""')
        self.assertFalse(selected.markers(text))

    def test_bad(self):
        for text in [b'(* @math *) x', b'(* @math a *) (* @math b *) x',
                     b'(* @math a *)', b'(* @math b', b'(* @math a *) Check x.']:
            with self.subTest(text=text), self.assertRaises(ValueError):
                selected.select([SimpleNamespace(source=text, sentences=[], path='f', line=lambda _: 1)])

    def test_multi(self):
        page = SimpleNamespace(path='F.v', line=lambda _: 1, text=lambda _: 'Axioms a b : Type.')
        s = reference.Sentence(0, 18, 'axiom',
                               [reference.Decl(n, 'axiom', 'Type') for n in ['F.a', 'F.b']])
        for bad in ['ambiguous', '=other missing', '=a', '[1.1.10]']:
            with self.assertRaises(ValueError):
                selected.entry(page, s, bad)
        self.assertEqual(selected.entry(page, s, '=a cue')[2].name, 'F.a')

    def test_protect(self):
        with TemporaryDirectory() as directory:
            user = Path(directory)/'anything.md'
            user.write_text('edited')
            with self.assertRaises(FileExistsError):
                selected.generate(Path(directory), Path.home(), 1)
            self.assertEqual(user.read_text(), 'edited')

    def test_generated_declaration(self):
        source = '(* @math [1.1.10] A bundle of α. *)\nProd Inductive S := field : Type.'.encode()
        start = source.index(b'Prod')
        decls = [reference.Decl('F.S.' + name, 'inductive', 'Type', line=2, page='F')
                 for name in ('S', 'field', 'pred')]
        decls[0].reading_type = '\x1eF.A\x1fA\x1d →\n  Type'
        sentence = reference.Sentence(start, len(source), 'ProdInductive', decls)
        page = SimpleNamespace(source=source, sentences=[sentence], path='F.v', stem='F',
                               line=lambda _: 2, text=lambda s: source[s.a:s.b].decode())
        row, = selected.select([page])
        self.assertEqual((row[2].name, row[4]), ('F.S.S', 'A →\n  Type'))
        self.assertIs(selected.entry(page, sentence, '=S.pred Condition.')[2], decls[2])
        decls[0].line = 1
        with self.assertRaisesRegex(ValueError, 'generating sentence'):
            selected.select([page])


class Views(unittest.TestCase):
    """Exercise the real templates with in-memory fixtures, without running Rocq."""

    @classmethod
    def setUpClass(cls):
        cls.root = selected.collect.ROOT
        cls.revision = 'a' * 40
        cls.layouts = {p: (selected.collect.HERE / 'fields' / p).read_text()
                       for p in (selected.INDEX, *selected.TOPICS)}
        cls.rows = []
        for text in cls.layouts.values():
            for group in selected.SLOT.findall(text):
                suffix = 'sample_' + group.replace('.', '_')
                decl = reference.Decl('HoTTM.Foundation.Equality.' + suffix, 'definition',
                                      'Type', line=1, page='Foundation/Equality')
                cls.rows.append((group, 10, decl, 'A reminder for $x_i$.', 'Type'))
        cls.files = selected.render(cls.rows, cls.root, revision=cls.revision)

    def test_navigation(self):
        self.assertEqual(self.files, selected.render(self.rows[::-1], self.root,
                                                     revision=self.revision))
        self.assertEqual(set(self.files), {*self.layouts, *('types-' + p for p in selected.TOPICS)})
        web = reference.BASE + '/blob/main/' + selected.DIRECTORY
        index = self.files[selected.INDEX]
        positions = [index.index(web + p + ')') for p in selected.TOPICS]
        self.assertEqual(positions, sorted(positions))
        for name, text in self.files.items():
            self.assertNotIn('@@', text)
            self.assertNotIn('@project', text)
            if name != selected.INDEX:
                self.assertIn(web + selected.INDEX, text)
            for _, url in selected.LINK.findall(text):
                self.assertTrue(url.startswith(reference.BASE + '/blob/'), url)
                if url.startswith(web):
                    target, _, anchor = url[len(web):].partition('#')
                    self.assertIn(target, self.files)
                    if anchor:
                        headings = re.findall(r'^## (.+)$', self.files[target], re.M)
                        self.assertIn(anchor, [selected.github_heading(h) for h in headings])
        for prefix in ('', 'types-'):
            analysis = self.files[prefix + 'analysis.md']
            metric = self.files[prefix + 'metrics.md']
            self.assertIn(web + prefix + 'metrics.md#84-the-real-line', analysis)
            self.assertIn(web + prefix + 'analysis.md#65-limits-of-real-sequences', metric)
            other = '' if prefix else 'types-'
            self.assertIn(web + other + 'analysis.md#65-limits-of-real-sequences', analysis)
            self.assertEqual('```text' in analysis, bool(prefix))
        self.assertIn('types-number-theory.md#41-division-and-b%C3%A9zout',
                      self.files['number-theory.md'])

    def test_reader_entry_points(self):
        web = reference.BASE + '/blob/main/'
        for path in ('README.md', 'docs/mathematical-reference.md'):
            text = (self.root / path).read_text()
            self.assertIn(web + selected.DIRECTORY + selected.INDEX, text)
            for _, url in selected.LINK.findall(text):
                if not url.startswith(web + selected.DIRECTORY):
                    continue
                page, _, anchor = url.removeprefix(web + selected.DIRECTORY).partition('#')
                self.assertIn(page, self.files)
                if anchor:
                    titles = re.findall(r'^## (.+)$', self.files[page], re.M)
                    self.assertIn(anchor, [selected.github_heading(t) for t in titles])
        readme = (self.root / 'README.md').read_text()
        for guide in ('docs/number-systems/README.md', 'docs/general-topology.md'):
            self.assertIn(web + guide, readme)

    def test_names_types_and_source_links(self):
        rows = self.rows.copy()
        typ = '∏ x : A,\n  ' + 'x → ' * 24 + 'x ```'
        for page in ('Foundation/Equality', 'Foundation/Equivalence'):
            name = 'HoTTM.' + page.replace('/', '.') + '.same'
            d = reference.Decl(name, 'definition', typ, line=2, page=page)
            rows.append(('1.1', 1, d, 'See [metrics](metrics.md).', typ))
        files = selected.render(rows, self.root, revision=self.revision)
        link = ('[`HoTTM.Foundation.Equality.same`](' + reference.BASE + '/blob/'
                + self.revision + '/Foundation/Equality.v#L2)')
        self.assertIn(link, files['hott.md'])
        self.assertIn(link, files['types-hott.md'])
        self.assertIn('````text\nHoTTM.Foundation.Equality.same :\n  ∏ x : A,\n', files['types-hott.md'])
        self.assertIn('/types-metrics.md)', files['types-hott.md'])
        self.assertNotIn(typ, files['hott.md'])
        with self.assertRaisesRegex(ValueError, 'Duplicate'):
            selected.render(rows + rows[-1:], self.root, revision=self.revision)

    def test_reject_bad_targets(self):
        links = selected.Links(self.layouts, self.root, self.revision, {})
        for bad in ('missing.md', 'analysis.md#6.5%20Wrong', '@project/Foundation/Missing.v',
                    '../other.md', '%2e%2e/other.md', 'https://example.invalid/', 'file:other',
                    '../number-systems/unknown.md', 'analysis.md#', 'metrics.md?x=1'):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                links.rewrite(f'[link]({bad})')
        for bad in ('[[other]]', '<!-- comment -->', '![picture](metrics.md)',
                    '<a href="other">', '[x][y]', 'unclosed $x', r'$\href{a}{b}$',
                    'See ' + str(self.root / 'README.md')):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                links.rewrite(bad)
        for line in (0, 10**8):
            with self.assertRaises(ValueError):
                links.source('Foundation/Equality.v', line)
        with self.assertRaisesRegex(ValueError, 'slot'):
            selected.render(self.rows[1:], self.root, revision=self.revision)
        row = (*self.rows[0][:-1], str(self.root / 'README.md'))
        with self.assertRaisesRegex(ValueError, 'address'):
            selected.render([row, *self.rows[1:]], self.root, revision=self.revision)

    def test_local_navigation_is_separate(self):
        config = {'targets': {'../general-topology.md': 'example.md'}, 'footer': 'Extra link'}
        local = selected.render(self.rows, self.root, local_links=config)
        self.assertIn('[General topology](example.md)', local[selected.INDEX])
        self.assertIn('Extra link', local[selected.INDEX])
        self.assertIn('(metrics.md#8.4%20The%20real%20line)', local['analysis.md'])
        self.assertIn('[Checked types](types-analysis.md)', local['analysis.md'])
        self.assertIn('Foundation/Equality.v#L1)', local['analysis.md'])
        with self.assertRaises(ValueError):
            selected.render(self.rows, self.root, revision=self.revision, local_links=config)
        with self.assertRaises(ValueError):
            selected.render(self.rows, self.root.parent, revision=self.revision)


class Revision(unittest.TestCase):
    def test_commit_and_bytes(self):
        with TemporaryDirectory() as tmp, patch.object(selected.collect, 'ROOT', Path(tmp).resolve()):
            root = selected.collect.ROOT

            def git(*args):
                return selected.collect.run(['git', '-c', 'user.name=Test',
                                             '-c', 'user.email=test@example.invalid', *args],
                                            cwd=root).decode().strip()

            git('init', '-q', '--template=', '--object-format=sha1')
            (root / 'Foundation.v').write_text('(* A *)\n')
            path = root / 'Mathematics' / 'Bézout + 1.v'
            path.parent.mkdir()
            path.write_text('(* B *)\n')
            git('add', '--', 'Foundation.v', 'Mathematics')
            tree = git('write-tree')
            rev = git('commit-tree', tree, '-m', 'Test')
            git('update-ref', 'HEAD', rev)
            self.assertIn(path.relative_to(root), selected.verify_revision(rev))
            links = selected.Links({}, root, rev, {})
            self.assertTrue(links.source('Mathematics/Bézout + 1.v', 1).endswith(
                '/Mathematics/B%C3%A9zout%20%2B%201.v#L1'))
            for bad in ('main', rev[:10], tree, git('commit-tree', tree, '-m', 'Other')):
                with self.subTest(bad=bad), self.assertRaises((RuntimeError, ValueError)):
                    selected.verify_revision(bad)
            extra = path.with_name('extra.v')
            extra.write_text('(* C *)')
            with self.assertRaisesRegex(ValueError, 'inventory'):
                selected.verify_revision(rev)
            extra.unlink()
            path.write_bytes(b'(* B *)\r\n')
            with self.assertRaisesRegex(ValueError, 'bytes'):
                selected.verify_revision(rev)
            path.write_text('(* Changed *)\n')
            git('add', '--', 'Mathematics')
            path.write_text('(* B *)\n')
            with self.assertRaises(RuntimeError):
                selected.verify_revision(rev)


if __name__ == '__main__':
    unittest.main()
