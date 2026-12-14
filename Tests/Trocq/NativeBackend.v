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

(* Look up the exact heads in both Elpi dispatchers, in the environment a
   downstream client receives. Matching an unqualified Some is insufficient. *)
Elpi Command check_native_option.
Elpi Accumulate Db derive.param2.db.
Elpi Accumulate Db trocq.db.
Elpi Accumulate lp:{{
  main [] :- coq.locate "HoTTM.Infra.RocqNumberBridge.option" I, coq.env.global I Head,
  std.forall [pr "option" "option_R", pr "Some" "Some_R", pr "None" "None_R"] (p\ sigma a b s d x y z\
    p = pr a b, coq.locate {calc ("HoTTM.Infra.RocqNumberBridge." ^ a)} s,
    coq.locate {calc ("Trocq.generic.Param_option." ^ b)} d, coq.env.global s x,
    param x x y, paramR x x z, coq.term->gref y d, coq.term->gref z d),
  std.forall [map0,map1,map2a,map2b,map3,map4] (m\
    std.forall [map0,map1,map2a,map2b,map3,map4] (n\ sigma id expected r\
      id is "Trocq.generic.Param_option.option_rel" ^ {map-class.to_string m} ^ {map-class.to_string n},
      coq.locate id expected, trocq.db.param-ind Head (pc m n) r, coq.term->gref r expected)).
}}.
Elpi check_native_option.

Section NativeSum.
  Context {A B X Y : Type} (a : A) (r : Param44.Rel A B) (s : Param44.Rel X Y).
  Definition native_sum_map := Param44.map _ _ (Param_native.Sum.Sum_rel44 _ _ r _ _ s).
  Example native_sum_map_computes :
    native_sum_map (Sum.inl a) = Sum.inl (Param44.map _ _ r a) := refl _.
  Definition native_option_map := Param44.map _ _ (Param_native.Option.option_rel44 _ _ r).
  Example native_option_map_computes :
    native_option_map (HoTTM.Infra.RocqNumberBridge.Some a) = HoTTM.Infra.RocqNumberBridge.Some (Param44.map _ _ r a) := refl _.
  Example native_option_map_none :
    native_option_map (@HoTTM.Infra.RocqNumberBridge.None A) = @HoTTM.Infra.RocqNumberBridge.None B := refl _.
End NativeSum.

Section Translate.
  Context (A B : Type) (r : Param44.Rel A B).
  Context (P Q : Type → Type) (consume : ∏ X Y, Param44.Rel X Y → Q Y → P X).
  Local Definition observe X Y (s : Param44.Rel X Y) := mkParam01 (consume X Y s).
  Trocq Use r observe Param_native.Option.option_rel44.
  Definition transfer_option (q : Q (RocqNumberBridge.option B)) : P (RocqNumberBridge.option A).
  Proof. trocq to (Q (RocqNumberBridge.option B)). exact q. Defined.
End Translate.

Section FunctionGraphTransfer.
  Context {A B : Type} (f : A → B) (x : A) (y : B) (p : f x = y).
  Example graph_transfer_fiber : Param40.R A B (Fun.toParam f) x y = function_relation f x y := refl _.
  Definition graph_transfer_point : FunctionGraph f :=
    RelatedPair.literal {| dom := x; cod := y; witness := p |}.
  Example graph_transfer_witness :
    (RelatedPair.witness graph_transfer_point : Param40.R A B (Fun.toParam f) x y) = p := refl _.
End FunctionGraphTransfer.
