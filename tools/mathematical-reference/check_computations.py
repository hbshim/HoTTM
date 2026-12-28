"""Check the reader against the actual compiled interfaces and their generated notes."""

import tempfile
from pathlib import Path

from collect import collect, sources
from reference import Reference, install_ids, load_pages

FILES = [
    "Foundation/BasicTypes.v", "Foundation/Equality.v", "Foundation/BasicHigherInductiveTypes.v",
    "Mathematics/Arithmetic/NaturalArithmetic.v", "Tests/Integration/CategoricalAlgebra.v",
    "Tests/Integration/HigherInductives.v", "Tests/Integration/SyntheticRewrite.v",
    "Foundation/EqualityAlgebra.v", "Foundation/PropositionalTruncation.v", "Infra/TrocqBridge.v",
    "Foundation/Equivalence.v", "Tests/Integration/Predicates.v", "Tests/Integration/TacticAvailability.v",
]


def main():
    index, _ = sources()
    with tempfile.TemporaryDirectory() as tmp:
        files = collect({path: index[path] for path in FILES}, Path(tmp), 2)
        ref = Reference(load_pages(files), "Reference", "test")
    install_ids(ref.decls, {}, {})
    foundation = "HoTTM.Foundation."
    nat = foundation + "BasicTypes.Nat."
    basic = foundation + "BasicHigherInductiveTypes.Circle."
    pred = "HoTTM.Mathematics.Arithmetic.NaturalArithmetic.nat_pred"
    clauses = ref.rules[pred]
    assert [r.formula() for r in clauses] == [r"$0 \mapsto 0$", r"$\mathsf{succ}\,n \mapsto n$"]
    assert all(r.kind == "judgmental" for r in clauses)
    assert [r.arguments[-1][0] for r in ref.rules[nat + "add"] if not r.law] == ["explicit+", "explicit+"]
    assert ref.eliminators[nat + "Fin"] == nat + "Fin_rect"
    assert len([r for r in ref.rules[nat + "Fin_rect"] if not r.law]) == 2
    assert nat + "fin_empty" not in ref.rules  # No constructor of Fin zero.
    # Its universal equivalence is a constructed record with large proof fields.
    cone = foundation + "Equivalence.IsoCommaCone.universal"
    assert cone in ref.decls
    assert all(r.law for r in ref.rules.get(cone, ()))
    namespace = "HoTTM.Tests.Integration."
    assert any(not r.law for r in ref.rules[namespace + "TacticAvailability.mark_rect"])
    assert any(r.law.endswith(".sort_field_computes") and r.kind == "judgmental"
               for r in ref.rules[namespace + "Predicates.PredicateTests.sort_field_pred"])
    assert any(r.arguments[0][0] == "bracket" for r in ref.rules[foundation + "Equality.eq_dom_rect"])
    assert any(r.arguments[0][0] == "brace" for r in ref.rules[foundation + "Equality.transport"])
    for field in ["pr1", "pr2"]:
        assert any(not r.law for r in ref.rules[foundation + "BasicTypes.Sig." + field])
    expected = [
        (basic + "Circle_rect", "Circle_rect_beta_base", "judgmental"),
        (basic + "Circle_rect", "Circle_rect_beta_loop", "propositional"),
        (foundation + "EqualityAlgebra.ProjectionLift.coordinate_type", "coordinate_type_refl", "judgmental"),
        (foundation + "PropositionalTruncation.PropTrunc_rect", "prop_trunc_rect_beta", "judgmental"),
        ("HoTTM.Tests.Integration.SyntheticRewrite.conjugate", "conjugate_comp", "judgmental"),
        ("HoTTM.Tests.Integration.SyntheticRewrite.conjugate", "conjugation_agrees", "propositional"),
    ]
    for owner, witness, kind in expected:
        matches = [r for r in ref.rules[owner] if r.law.rpartition(".")[2] == witness]
        assert len(matches) == 1 and matches[0].kind == kind, (owner, witness, matches)
    assert any(not r.law for r in ref.rules["HoTTM.Infra.TrocqBridge.id_to_param"])
    agreement = next(r for r in ref.rules[foundation + "Equality.eq_dom_rect"] if r.law.endswith(".substitution_realization"))
    assert agreement.kind == "propositional" and any("identity :" in h for h in agreement.hypotheses)
    assert not agreement.fits_inline()
    equality = ref.render(next(p for p in ref.pages if p.path == "Foundation/Equality.v"))
    assert "longer clause" in equality and ref.declaration_link(agreement.law) in equality
    assert agreement.formula() not in equality
    # Exercise the same renderer used by the vault, including anchor navigation.
    rendered = ref.render(next(p for p in ref.pages if p.path == "Mathematics/Arithmetic/NaturalArithmetic.v"))
    block = rendered.split("### nat&#95;pred\n", 1)[1].split("\n### ", 1)[0]
    assert block.index(" Declaration\n") < block.index("Computation rules") < block.index("Exported type")
    assert clauses[1].formula() in block and "Reference/Foundation/BasicTypes#^d-" in block
    print("Verified open constructor clauses, HIT point and edge laws, projection lifts, rewriting and rendered links.")


if __name__ == "__main__":
    main()
