# Trocq from Ltac2

The HoTTM backend exports Ltac2 as the default proof language. The ordinary public foundation import makes both substitution and relational transfer available. Standalone clients of the backend can import `Trocq.Trocq`.

| Form | Mathematical operation |
| --- | --- |
| `trocq.` | Infer a target judgement from the registered translations. |
| `trocq to B.` | Transfer a goal to the stated target. |
| `trocq with R S.` | Use these translation labels, in order. |
| `trocq to B with R S.` | Supply both a target and translation labels. |

For a computed target or list of labels, call `TrocqLtac2.transfer : constr option -> ident list -> unit`. For instance, `TrocqLtac2.transfer (Some (Constr.type (Control.hyp h))) labels` uses the type of a local hypothesis. An empty label list selects the default registrations. The public vernacular commands `Trocq Use`, `Trocq RelatedWith` and `Trocq Coercion On` use the same databases. [Native entry points](../generic/TrocqLtac2.v) · [Tests](../tests/unit_ltac2.v)

Rocq-Elpi 3.4.0 exposes its `elpi` tactic entry through the Ltac1 grammar. Four argument adapters in `TrocqLtac2.v` pass an inferred or supplied goal and labels, a relation with a goal motive, or a relation with a hypothesis. A fifth adapter in HoTTM’s bridge queries registered companion equivalences. Checking certificates, choosing a direction and constructing the new hypothesis are native Ltac2 operations. Elpi performs the relational translation and returns a typed value. [Elpi entry point](../elpi/tactic.elpi) · [HoTTM bridge](../../../Infra/TrocqBridge.v)
