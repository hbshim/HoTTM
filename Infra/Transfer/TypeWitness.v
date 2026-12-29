(* HoTTM adaptation of Trocq. Distributed under LGPL-3.0. *)
From Trocq Require Import Hierarchy.
Require Import HoTTM.Foundation.Equality.
Import HoTTNotations.NativePathNotation.

Definition eq_relation {A B : Type} (p : A = B) : Param44.Rel A B :=
  @Equality.transport Type (Param44.Rel A) A B p (id_Param44 A).

(* The native path lives in the universe containing Type@{i}. *)
Definition relation_type_eq@{i j} :=
  ∏ (A B : Type@{i}), Param44.Rel@{i} A B → @Equality.eq@{j} Type@{i} A B.
Definition relation_transport_section@{i j} (code : relation_type_eq@{i j}) :=
  ∏ (A B : Type@{i}) (r : Param44.Rel@{i} A B), eq_relation (code A B r) = r.

Section UniverseRules.
  Universe i j.
  Constraint i < j.
  Context (code : relation_type_eq@{i j}).
  Local Notation U := Type@{i}.
  Local Notation R := Param44.Rel@{i}.
  Local Notation SR := (sym_rel@{j} R).

  Let reverse_encode (A B : U) (r : R B A) := (code B A r)⁻¹%_eq.
  Let reverse_decode (A B : U) (p : A = B) : R B A := eq_relation (p⁻¹%_eq).

  Definition Map2b_Type44 : @Map2b.Has@{j} U U R :=
    @Map2b.BuildHas U U R (id U) code.
  Definition Map2b_Type_sym44 : @Map2b.Has@{j} U U SR :=
    @Map2b.BuildHas U U SR (id U) reverse_encode.
  Definition Map3_Type44 : @Map3.Has@{j} U U R :=
    @Map3.BuildHas U U R (id U) (@eq_relation) code.
  Definition Map3_Type_sym44 : @Map3.Has@{j} U U SR :=
    @Map3.BuildHas U U SR (id U) reverse_decode reverse_encode.

  Context (section : relation_transport_section@{i j} code).
  Definition Map4_Type44 : @Map4.Has@{j} U U R :=
    @Map4.BuildHas U U R (id U) (@eq_relation) code section.
  Definition Map4_Type_sym44 : @Map4.Has@{j} U U SR :=
    @Map4.BuildHas U U SR (id U) reverse_decode reverse_encode
      (fun A B r => (ap eq_relation (Eq.invol (code B A r)) · section B A r)%_eq).
End UniverseRules.
