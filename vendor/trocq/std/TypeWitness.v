(* HoTTM adaptation of Trocq. Distributed under LGPL-3.0. *)
From Trocq Require Import Hierarchy NativeEquality.
Require Import HoTTM.Foundation.Equality.
Local Notation "x = y" := (Equality.eq x y) : type_scope.

Definition path_relation {A B : Type} (p : A = B) : Param44.Rel A B :=
  @Equality.transport Type (Param44.Rel A) A B p (id_Param44 A).

(* The native path lives in the universe containing Type@{i}. *)
Definition RelationPath@{i j} :=
  ∏ (A B : Type@{i}), Param44.Rel@{i} A B → @Equality.eq@{j} Type@{i} A B.
Definition RelationSection@{i j} (code : RelationPath@{i j}) :=
  ∏ (A B : Type@{i}) (r : Param44.Rel@{i} A B), path_relation (code A B r) = r.

Section UniverseRules.
  Universe i j.
  Constraint i < j.
  Context (code : RelationPath@{i j}).
  Local Notation U := Type@{i}.
  Local Notation R := Param44.Rel@{i}.
  Local Notation SR := (sym_rel@{j} R).

  Let encode (A B : U) (r : R A B) := to_rocq_eq (code A B r).
  Let decode (A B : U) (p : Logic.eq A B) : R A B :=
    path_relation (from_rocq_eq p).
  Let reverse_encode (A B : U) (r : R B A) := to_rocq_eq ((code B A r)⁻¹).
  Let reverse_decode (A B : U) (p : Logic.eq A B) : R B A :=
    path_relation ((from_rocq_eq p)⁻¹).

  Definition Map2b_Type44 : @Map2b.Has@{j} U U R :=
    @Map2b.BuildHas U U R (fun X => X) encode.
  Definition Map2b_Type_sym44 : @Map2b.Has@{j} U U SR :=
    @Map2b.BuildHas U U SR (fun X => X) reverse_encode.
  Definition Map3_Type44 : @Map3.Has@{j} U U R :=
    @Map3.BuildHas U U R (fun X => X) decode encode.
  Definition Map3_Type_sym44 : @Map3.Has@{j} U U SR :=
    @Map3.BuildHas U U SR (fun X => X) reverse_decode reverse_encode.

  Context (section : RelationSection@{i j} code).
  Definition Map4_Type44 : @Map4.Has@{j} U U R :=
    @Map4.BuildHas U U R (fun X => X) decode encode
      (fun A B r => to_rocq_eq
        (ap path_relation (native_roundtrip (code A B r)) · section A B r)).
  Definition Map4_Type_sym44 : @Map4.Has@{j} U U SR :=
    @Map4.BuildHas U U SR (fun X => X) reverse_decode reverse_encode
      (fun A B r => to_rocq_eq
        (ap path_relation
           (ap Eq.inv (native_roundtrip ((code B A r)⁻¹)) · Eq.invol (code B A r))
         · section B A r)).
End UniverseRules.
