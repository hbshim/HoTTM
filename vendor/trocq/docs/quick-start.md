# Trocq in HoTTM

Trocq translates a judgement through relations on its types and operations. The translation determines the direction and strength of the witness it needs. Import `HoTTM.Foundation` in an ordinary HoTTM file. The tutorial’s examples are compiled with the project. [Build instructions](../INSTALL.md) · [Executable tutorial](../../../docs/trocq-tutorial.md)

## Choosing the mathematical operation

| Given | Use | Example |
| --- | --- | --- |
| An equality `p : a = b` | `rewrite p.` or `rewrite p in H.` | Substituting equal indices in a family. |
| An identification of types by a specified equivalence | `rewrite (ua e) in f.` | A change of representation of an endomorphism computes to conjugation. A transparent name for the same equality works too. |
| A certificate relating an opaque identification to chosen maps | `trocq_path p using e by k in H as K.` | Retaining a known computation when the equality proof is opaque. |
| A relation with a map in the direction needed | `trocq_relation r in H as K.`, or `trocq.` with registered witnesses | Reducing integers modulo a positive modulus preserves operations but loses distinctions among representatives. |
| A new datatype or independently chosen operation | Register the derived datatype rule or prove the operation respects the relation | The tutorial derives a lifting on boxes and transfers fixed-point laws for two related operations. |

A hypothesis moves forward. To prove a goal through a new goal, Trocq needs a map back. A relation between inputs occurs contravariantly in a function type. The hierarchy records the extra witnesses a particular translation needs. [Relational hierarchy](../../../docs/trocq-architecture.md#directional-information-in-a-relation) · [Ltac2 forms](ltac2.md)

## Mathematical examples

| Original case study | HoTTM application |
| --- | --- |
| [Reduction of integers](../examples/std/int_to_Zp.v) | A section picks a representative of each residue. The split quotient transfers a law about squaring to a congruence on integer representatives. |
| [Squares and cubes modulo seven](../examples/std/square_and_cube_mod7.v) | An integer that is both a square and a cube is congruent to zero or one modulo seven. Rewriting the squaring operation also supplies an operation on seven finite indices. |
| [A cubic obstruction modulo nine](../examples/std/flt3_step.v) | If the product of three integers is nonzero modulo three, their cubes cannot satisfy $a^3+b^3=c^3$. Reduction from modulus nine to three is a ring homomorphism. |
| [Vectors and tuples](../examples/std/Vector_tuple.v) | A word of length $n$ represents a number below $2^n$. Writing and then reading the same bit recovers the supplied bit. |

The four originals retain their Mathematical Components dependencies as historical examples. The native applications use HoTTM’s arithmetic and finite tuples. [Arithmetic constructions](../../../Mathematics/NumberTheory/FermatLittleTheorem.v) · [Checked applications](../../../Tests/Integration/ModularTransfer.v)

Other worked translations include unary and binary natural numbers, and the split relation between lists and optional values. For the original exposition and software conventions see the tutorial accompanying the paper. [Binary numerals](../examples/peano_bin_nat.v) · [Lists and options](../examples/list_option.v) · [Original Trocq tutorial](https://github.com/rocq-community/trocq/blob/6535cc65386464058f1848a8302971f93dfeb5c8/docs/quick-start.md)
