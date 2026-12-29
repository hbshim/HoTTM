(*****************************************************************************)
(*                            *                    Trocq                     *)
(*  _______                   *       Copyright (C) 2023 Inria & MERCE       *)
(* |__   __|                  *    (Mitsubishi Electric R&D Centre Europe)   *)
(*    | |_ __ ___   ___ __ _  *       Cyril Cohen <cyril.cohen@inria.fr>     *)
(*    | | '__/ _ \ / __/ _` | *       Enzo Crance <enzo.crance@inria.fr>     *)
(*    | | | | (_) | (_| (_| | *   Assia Mahboubi <assia.mahboubi@inria.fr>   *)
(*    |_|_|  \___/ \___\__, | ************************************************)
(*                        | | * This file is distributed under the terms of  *)
(*                        |_| * GNU Lesser General Public License Version 3  *)
(*                            * see LICENSE file for the text of the license *)
(*****************************************************************************)

From Trocq Require Export Stdlib Hierarchy.

Set Universe Polymorphism.

Import HoTTNotations.
Local Open Scope path_scope.
Local Open Scope fibration_scope.

Module Fun.
Section Fun.
Universe i.
Context {A B : Type@{i}} (f : A -> B) (g : B -> A).
Definition toParam : Param40.Rel@{i} A B :=
  @Param40.BuildRel A B (HoTTM.Foundation.Quiver.function_relation f)
     (@Map4.BuildHas@{i} _ _ _ _
       (fun _ _ => idmap) (fun _ _ => idmap) (fun _ _ _ => (Equality.refl _)))
     (@Map0.BuildHas@{i} _ _ _).

Definition toParamSym : Param04.Rel@{i} A B :=
  @Param04.BuildRel A B (sym_rel (HoTTM.Foundation.Quiver.function_relation g))
     (@Map0.BuildHas@{i} _ _ _)
     (@Map4.BuildHas@{i} _ _ _ g (fun _ _ => idmap) (fun _ _ => idmap)
        (fun _ _ _ => (Equality.refl _))).
End Fun.
End Fun.

Module SplitInj.
Section SplitInj.
Universe i.
Context {A B : Type@{i}}.
Definition fromParam (R : Param2a2b.Rel@{i} A B) : Homotopy.LeftInverse.LeftInverse (map R) :=
  {| Homotopy.LeftInverse.inverse := comap R;
     Homotopy.LeftInverse.unit := fun a => (R_in_comap R _ _ (map_in_R R _ _ idpath))^ |}.

Section to.
Context {f : A -> B} (s : Homotopy.LeftInverse.LeftInverse f).
Let g := @Homotopy.LeftInverse.inverse _ _ f s.
Let section_in_retract b a (p : f a = b) : g b = a :=
  Equality.transport (fun y => g y = a) p (Homotopy.LeftInverse.unit f s a)^.

Definition toParam : Param42b.Rel@{i} A B :=
  @Param42b.BuildRel A B (HoTTM.Foundation.Quiver.function_relation f) (Param40.covariant _ _ (Fun.toParam f))
    (@Map2b.BuildHas B A _ g section_in_retract).

Definition toParamSym : Param2b4.Rel@{i} B A := Param42b_sym _ _ toParam.

End to.
End SplitInj.
End SplitInj.

Module SplitSurj.
Section SplitSurj.
Universe i.
Context {A B : Type@{i}}.
Definition fromParam (R : Param2b2a.Rel@{i} A B) : Homotopy.RightInverse.RightInverse (map R) :=
  {| Homotopy.RightInverse.inverse := comap R;
     Homotopy.RightInverse.counit := fun b => R_in_map R _ _ (comap_in_R R _ _ idpath) |}.

Section to.
Context {f : A -> B} (s : Homotopy.RightInverse.RightInverse f).
Let g := @Homotopy.RightInverse.inverse _ _ f s.
Let section_in_retract b a (p : g b = a) : f a = b :=
  Equality.transport (fun x => f x = b) p (Homotopy.RightInverse.counit f s b).

Definition toParam : Param42a.Rel@{i} A B :=
  @Param42a.BuildRel A B (HoTTM.Foundation.Quiver.function_relation f) (Param40.covariant _ _ (Fun.toParam f))
    (@Map2a.BuildHas B A _ g section_in_retract).

Definition toParamSym : Param2a4.Rel@{i} B A := Param42a_sym _ _ toParam.

End to.
End SplitSurj.
End SplitSurj.

(* A half-adjoint equivalence represents its forward graph in both directions.
   Its native triangle is exactly what the reverse Map4 section needs. *)
Section EquivalenceGraph.
  Universe i.
  Context {A B : Type@{i}} (e : Equivalence.Equiv.Equiv A B).
  Let f := Equivalence.Equiv.map e.
  Let g := Equivalence.Equiv.inverse e.
  Let from_inverse b a (q : g b = a) : f a = b :=
    Equality.ap f q^ @ Equivalence.Equiv.counit e b.
  Let to_inverse b a (p : f a = b) : g b = a :=
    Equality.transport (fun y => g y = a) p (Equivalence.Equiv.unit e a)^.

  Let inverse_section b a (p : f a = b) : from_inverse b a (to_inverse b a p) = p.
  Proof.
    revert b p. apply (Equality.eq_dom_rect (f a)).
    exact (Equality.ap (fun q => Equality.ap f q @ Equivalence.Equiv.counit e (f a))
                       (Equality.Eq.invol (Equivalence.Equiv.unit e a))
           @ Equality.ap (fun q => q @ Equivalence.Equiv.counit e (f a)) (Equivalence.Equiv.right_coherence e a)
           @ Equality.Eq.linv (Equivalence.Equiv.counit e (f a))).
  Defined.

  Definition equiv_to_param : Param44.Rel@{i} A B :=
    @Param44.BuildRel A B (HoTTM.Foundation.Quiver.function_relation f) (Param40.covariant _ _ (Fun.toParam f))
      (@Map4.BuildHas B A _ g from_inverse to_inverse inverse_section).
End EquivalenceGraph.

(* Weak witnesses for observations with an unconstrained relation. *)

Definition mkParam00@{i} {X Y : Type@{i}} : Param00.Rel@{i} X Y
  := Param00.BuildRel X Y (fun _ _ => BasicTypes.One.One@{i}) (Map0.BuildHas X Y _) (Map0.BuildHas Y X _).

Definition mkParam10@{i} {X Y : Type@{i}} (f : X -> Y) : Param10.Rel@{i} X Y
  := Param10.BuildRel X Y (fun _ _ => BasicTypes.One.One@{i}) (Map1.BuildHas X Y _ f) (Map0.BuildHas Y X _).

Definition mkParam01@{i} {X Y : Type@{i}} (f : X -> Y) : Param01.Rel@{i} Y X
  := Param01.BuildRel Y X (fun _ _ => BasicTypes.One.One@{i}) (Map0.BuildHas Y X _) (Map1.BuildHas X Y _ f).

Definition mkParam11@{i} {X Y : Type@{i}} (f : X -> Y) (g : Y -> X) : Param11.Rel@{i} X Y
  := Param11.BuildRel X Y (fun _ _ => BasicTypes.One.One@{i}) (Map1.BuildHas X Y _ f) (Map1.BuildHas Y X _ g).

Definition mkParam2a0 {X Y : Type} (f : X -> Y) : Param2a0.Rel X Y
  := Param2a0.BuildRel X Y (HoTTM.Foundation.Quiver.function_relation f) (Map2a.BuildHas X Y _ f (fun _ _ e => e)) (Map0.BuildHas Y X _).

Definition mkParam2b0 {X Y : Type} (f : X -> Y) : Param2b0.Rel X Y
  := Param2b0.BuildRel X Y (HoTTM.Foundation.Quiver.function_relation f) (Map2b.BuildHas X Y _ f (fun _ _ e => e)) (Map0.BuildHas Y X _).

Definition mkParam30 {X Y : Type} (f : X -> Y) : Param30.Rel X Y
  := Param30.BuildRel X Y (HoTTM.Foundation.Quiver.function_relation f) (Map3.BuildHas X Y _ f (fun _ _ e => e) (fun _ _ e => e)) (Map0.BuildHas Y X _).

Definition mkParam03 {X Y : Type} (f : X -> Y) : Param03.Rel Y X
  := Param03.BuildRel Y X (sym_rel (HoTTM.Foundation.Quiver.function_relation f)) (Map0.BuildHas Y X _) (Map3.BuildHas X Y _ f (fun _ _ e => e) (fun _ _ e => e)).
