"""Enforce the same kernel assumptions in the production and standalone builds."""


def check_kernel_context(summary, mathematics):
    expected = {"HoTTM.Foundation.Equivalence." + n for n in
                ("ua", "ua_unit", "ua_counit", "ua_right_coherence")}
    if mathematics:
        expected.add("HoTTM.Foundation.Logic.lem")
        expected.update("HoTTM.Foundation.FreeEqualityGroupoid.FreeEqualityGroupoid." + n
                        for n in ("mor", "FreeEqualityGroupoid_compt1"))
    axioms = summary.partition("* Axioms:")[2].partition("* Constants")[0].splitlines()
    if {line.strip() for line in axioms if line.strip()} != expected or not all(
            s in summary for s in ("Set is predicative", "Rewrite rules are not allowed",
                                   "type-in-type: <none>", "unsafe (co)fixpoints: <none>",
                                   "positivity is assumed: <none>")):
        raise ValueError(f"Unexpected kernel context:\n{summary}")
