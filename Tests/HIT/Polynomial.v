From HoTTM.Mathematics Require Import HigherCells.
Higher Inductive Tree (I : Type) (S : I → Type) (B : ∏ i : I, S i → Type)
    (child : ∏ (i : I) (s : S i), B i s → I) : I → Type :=
  node : ∏ (i : I) (s : S i), (∏ b : B i s, Tree I S B child (child i s b)) → Tree I S B child i.

Section Trees.
  Context (I : Type) (S : I → Type) (B : ∏ i, S i → Type)
    (child : ∏ i s, B i s → I).
  Local Notation T := (Tree I S B child).
  Context (P : ∏ i, T i → Type)
    (d : ∏ i s (k : ∏ b, T (child i s b)),
      (∏ b, P (child i s b) (k b)) → P i (node I S B child i s k)).
  Higher Definition grow : ∏ (i : I) (x : Tree I S B child i), P i x := node => d.
  Definition beta_node i s k :
    grow i (node I S B child i s k) = d i s k (λ b ↦ grow (child i s b) (k b)) :=
    grow_beta_node i s k.
End Trees.
Print Assumptions beta_node.
Fail Higher Inductive Negative := wrap : (Negative → Two) → Negative.

Higher Inductive Chain := | stop : Chain | add : Chain → Chain.
Higher Inductive Each (I : Type) (L : I → Type) : I → Type :=
  zero : ∏ i : I, Each I L i;
  spin : ∏ i : I, L i → Each I L i → zero i = zero i.

Section EachRules.
  Context (I : Type) (L : I → Type) (P : ∏ i, Each I L i → Type)
    (b : ∏ i, P i (zero I L i))
    (d : ∏ i l x, P i x → Sig.lift (P i) (spin I L i l x) (b i) (b i)).
  Higher Definition sections : ∏ (i : I) (x : Each I L i), P i x := spin => d; zero => b.
  Definition happens i l x : apd (sections i) (spin I L i l x) = d i l x (sections i x) :=
    sections_beta_spin i l x.
End EachRules.
Print Assumptions happens.




(** A leaf has no inputs. A fork has one input of each color. *)
Definition labels (_ : Two) := Two.
Definition branches (_ : Two) := Two.Two_rect (λ _ ↦ Type) Zero Two.
Definition color (i : Two) : ∏ s, branches i s → Two :=
  Two.Two_rect (λ s ↦ branches i s → Two) (Zero_rect (λ _ ↦ Two)) (id Two).
Definition Forest := Tree Two labels branches color.
Definition leaf (i : Two) : Forest i :=
  node Two labels branches color i Two.zero (Zero_rect (λ b ↦ Forest (color i Two.zero b))).
Definition fork (i : Two) (l : Forest Two.zero) (r : Forest Two.one) : Forest i :=
  node Two labels branches color i Two.one (Two.Two_rect Forest l r).
Fail Definition wrong : Forest Two.zero := leaf Two.one.
