(** Check the mathematical adapters and the six native datatype registrations. *)
From Trocq Require Import Trocq Param_sigma.
From HoTTM.Infra Require Import TrocqBridge.

(* A smaller target total space detects an interchange of the two internal levels. *)
Definition sigma_section@{small large | small < large} :=
  @sig_R_in_mapK@{small small small small small large small small}.

Section Witnesses.
  Context {A B C : Type} (R : A → B → Type) (S : B → C → Type) (a : A) (b : B) (c : C).
  Example converse_computes : sym_rel R b a = R a b := refl _.
  Example middle_witness (r : R a b) (s : S b c) :
    Sig.pr1 ((b,(r,s)) : R_trans R S a c) = b := refl _.
End Witnesses.

Check Param_native.Zero.Zero_rel44. Check Param_native.One.One_rel44.
Check Param_native.Two.Two_rel44. Check Param_native.Nat.Nat_rel44.
Check Param_native.Sum.Sum_rel44. Check Param_native.Option.option_rel44.

Trocq Check Binary HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_R.
Trocq Check Binary HoTTM.Infra.RocqNumberBridge.Some Trocq.generic.Param_option.Some_R.
Trocq Check Binary HoTTM.Infra.RocqNumberBridge.None Trocq.generic.Param_option.None_R.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel00.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel01.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel02a.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel02b.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel03.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel04.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel10.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel11.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel12a.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel12b.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel13.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel14.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel2a0.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel2a1.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel2a2a.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel2a2b.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel2a3.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel2a4.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel2b0.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel2b1.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel2b2a.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel2b2b.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel2b3.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel2b4.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel30.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel31.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel32a.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel32b.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel33.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel34.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel40.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel41.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel42a.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel42b.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel43.
Trocq Check Lift HoTTM.Infra.RocqNumberBridge.option Trocq.generic.Param_option.option_rel44.
Fail Trocq Check Binary HoTTM.Infra.RocqNumberBridge.Some Trocq.generic.Param_option.None_R.
Section NativeSum.
  Context {A B X Y : Type} (a : A) (r : Param44.Rel A B) (s : Param44.Rel X Y).
  Definition native_sum_map := Param44.map _ _ (Param_native.Sum.Sum_rel44 _ _ r _ _ s).
  Example native_sum_map_computes :
    native_sum_map (Sum.inl a) = Sum.inl (Param44.map _ _ r a) := refl _.
  Definition native_option_map := Param44.map _ _ (Param_native.Option.option_rel44 _ _ r).
  Example native_option_map_computes :
    native_option_map (Some a) = Some (Param44.map _ _ r a) := refl _.
  Example native_option_map_none :
    native_option_map (@None A) = @None B := refl _.
End NativeSum.

Section Translate.
  Context (A B : Type) (r : Param44.Rel A B).
  Context (P Q : Type → Type) (consume : ∏ X Y, Param44.Rel X Y → Q Y → P X).
  Local Definition observe X Y (s : Param44.Rel X Y) := mkParam01 (consume X Y s).
  Trocq Use r observe Param_native.Option.option_rel44.
  Definition transfer_option (q : Q (option B)) : P (option A).
  Proof. trocq to (Q (option B)). exact q. Defined.
End Translate.

Section FunctionGraphTransfer.
  Context {A B : Type} (f : A → B) (x : A) (y : B) (p : f x = y).
  Example graph_transfer_fiber : Param40.R A B (Fun.toParam f) x y = function_relation f x y := refl _.
  Definition graph_transfer_point : FunctionGraph f :=
    RelatedPair.literal {| dom := x; cod := y; witness := p |}.
  Example graph_transfer_witness :
    (RelatedPair.witness graph_transfer_point : Param40.R A B (Fun.toParam f) x y) = p := refl _.
End FunctionGraphTransfer.
