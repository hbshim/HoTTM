"""Generate a subject index from the project's discharged mathematical outlines."""
from collections import Counter, defaultdict
import argparse
from pathlib import Path
import csv
import tempfile
import re
import sys
from urllib.parse import quote

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "tools/mathematical-reference"))
import collect
import reference

# Keep filenames stable when a chapter moves or the public spelling changes.
groups = {
    "Algebra": "Groups CommutativeRings Fields OrderedRings Rings RingIdentities",
    "Integers": "Decisions NaturalArithmetic Integers FormalDifferences IntegerComparison OrderedIntegers Division FormalDivision EuclideanDomain FormalBezout Bezout Arithmetic Polynomials",
    "Applications": "LeastWitness BinaryNaturals BinaryWords FiniteTypes Divisibility Primes Factorization IntegerFactorization FiniteGroups FiniteFields Residues PrimeResidues FundamentalTheoremOfArithmetic FermatLittleTheorem",
    "Rationals": "Fractions Rationals RationalOrder RationalExtension RationalMaps",
    "Bisection": "RationalIntervals Bisection Archimedean DyadicPrecision",
    "Cuts": "Precision Dedekind",
    "Cauchy": "Cauchy RegularCompletion",
    "Comparison": "RealComparison Reindex RealEmbedding CauchyField",
    "Completeness": "Completeness",
    "Addition": "CutAddition",
    "Multiplication": "CutProduct CutDifferences SignedProduct",
    "Field": "RealOrder Reciprocal RealField",
    "Roots": "SquareDensity SquareRoot BisectionValue",
    "Norms": "Polarization NormLaws Norms",
    "Tower": "NumberSystems",
    "Locators": "Locators LocatorSearch SquareRootTwo",
    "Complex": "Squares Complex",
    "Quaternions": "Quaternions",
}
paths = {}
for chapter, names in groups.items():
    for name in names.split():
        hits = [p for p in (ROOT / "Mathematics").rglob(name + ".v") if len(p.relative_to(ROOT).parts) <= 3]
        if name == "Completeness":
            hits = [ROOT / "Mathematics/Analysis/Completeness.v"]
        if len(hits) != 1:
            raise ValueError((name, hits))
        path = hits[0].relative_to(ROOT)
        paths[str(path)] = "HoTTM." + ".".join(path.with_suffix("").parts)

def outlines(captures):
    # A directory supplied for incremental review must contain complete captures.
    # Page rechecks the SHA-256 of every source before interpreting any offsets.
    if captures:
        files = {p: captures / (lib + ".json.gz") for p, lib in paths.items()}
        return {Path(p.path).stem: p for p in reference.load_pages(files)}
    with tempfile.TemporaryDirectory(prefix="number-outlines-") as folder:
        files = collect.collect(paths, Path(folder), 3)
        return {Path(p.path).stem: p for p in reference.load_pages(files)}

def show(text):
    return reference.MARKED.sub(lambda match: match[2] or match[1], text)

def write(path, text, revision):
    if revision:
        def address(match):
            url = match[1]
            target = (path.parent / url).resolve().relative_to(ROOT)
            if target.suffix == '.v':
                return '](' + reference.source_url(revision, target.as_posix()) + (match[2] or '') + ')'
            return '](' + reference.source_url('main', target.as_posix()) + (match[2] or '') + ')'

        text = re.sub(r'\]\(([^\s()#]+)(#[^\s()]*)?\)', address, text)

    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_text("\n".join(line.rstrip() for line in text.splitlines()).rstrip() + "\n", encoding="utf-8")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('captures', nargs='?', type=Path)
    parser.add_argument('--public', metavar='COMMIT')
    args = parser.parse_args()
    if args.public:
        import selected
        selected.verify_revision(args.public)
    pages = outlines(args.captures)
    mapping = defaultdict(list)
    with (HERE.parent / "declaration-renames.tsv").open(encoding="utf-8") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            if row["former"].startswith(("HoTTM.FermatLittleTheorem.", "HoTTM.FundamentalTheoremOfArithmetic.")):
                mapping[row["current"]].append(row["former"])
    names = set()
    total = Counter()
    index = ["# Number systems by subject", "[Reading order](README.md) · [Migration by name](Moves.md)",
             "Choose a module to see its import, an explanation, the type after section discharge and the generating source. Local notation and transfer machinery are listed apart from the main declarations. The types use the printer context of each module. Open the indicated scopes before copying notation."]
    moves = ["# Where did a name move?", "[Subject index](Index.md) · [What to import](Applications.md)",
             "The old module prefixes below are relative to `HoTTM`. Follow the new name to its checked declaration. Several earlier names may lead to the same declaration."]
    targets = {}
    for chapter, modules in groups.items():
        title = (HERE / (chapter+".md")).read_text().splitlines()[0][2:]
        index.extend(["## "+title, f"[Read this chapter]({chapter}.md)", "| Module | Declarations | Transfer helpers | Notation entries |\n| --- | ---: | ---: | ---: |"])
        for module in modules.split():
            page = pages[module]
            body = [f"# {module}", f"[{title}](../{chapter}.md) · [Subject index](../Index.md) · [Source](../../../{page.path})", "```text\nRequire Import "+page.lib+".\n```"]
            sections = defaultdict(list)
            used = set()
            for s in page.sentences:
                for d in s.items:
                    src = f"[Line {d.line}](../../../{page.path}#L{d.line})"
                    if d.kind in ("not","abbrev"):
                        sections["Notation in context"].append(src+" · `"+' '.join(page.text(s).split()).replace("`","")+"`")
                        continue
                    assert d.name not in names, d.name
                    names.add(d.name)
                    short = d.name.removeprefix(page.lib+".")
                    anchor = quote(short, safe='')
                    if args.public:
                        base = selected.github_heading(short)
                        anchor = base
                        suffix = 0
                        while anchor in used:
                            suffix += 1
                            anchor = f'{base}-{suffix}'
                        used.add(anchor)
                    target = f"Modules/{module}.md#{anchor}"
                    targets[d.name] = target
                    category = {
                        "NativeTrocqUse": "Transfer helpers",
                        "NativeTrocqDerive": "Transfer helpers",
                        "ProdInductive": "Structures and generated fields",
                        "inductive": "Inductives and rules",
                    }.get(s.kind, "Definitions and results")
                    ty = show(d.reading_type or d.typ).strip()
                    assert not re.search(r"[\x1d-\x1f]",ty)
                    sections[category].append(f"### {short}\n\n{src} · {d.kind}\n\n```text\n{ty}\n```")
            for label in ("Definitions and results","Structures and generated fields","Inductives and rules","Transfer helpers","Notation in context"):
                if sections[label]:
                    body.extend(["## "+label,*sections[label]])
            if not any(sections.values()):
                body.append("This umbrella import re-exports the arithmetic modules. See the subject index for their declarations.")
            h,n = len(sections["Transfer helpers"]),len(sections["Notation in context"])
            k = sum(map(len,sections.values())) - h - n
            total.update(declarations=k,helpers=h,notation=n)
            index[-1] += f"\n| [{module}](Modules/{module}.md) | {k} | {h} | {n} |"
            write(HERE / "Modules" / (module+".md"),"\n\n".join(body), args.public)
    if set(mapping) - names:
        raise ValueError(sorted(set(mapping)-names))
    for old in ("FundamentalTheoremOfArithmetic","FermatLittleTheorem"):
        moves.append("## "+old)
        rows = sorted((s,t) for t,former in mapping.items() for s in former if s.startswith("HoTTM."+old+"."))
        moves.append("\n".join(f"- `{s.split('.',2)[2]}` → [`{t.removeprefix('HoTTM.Mathematics.')}`]({targets[t]})" for s,t in rows))
    summary = f"{len(pages)} modules, {total['declarations']:,} declarations, {total['helpers']} transfer helpers and {total['notation']} notation entries. All {sum(map(len,mapping.values()))} old addresses in the two theorem-file families have targets."
    index.insert(2,summary)
    write(HERE / "Index.md","\n\n".join(index), args.public)
    write(HERE / "Moves.md","\n\n".join(moves), args.public)
    print(summary)

if __name__ == "__main__":
    main()
