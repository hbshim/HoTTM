From HoTTM.Infra Require Import TrocqBridge.
From HoTTM.Foundation Require Import Equivalence.
Definition dep_transfer (A B : Type) (r : Param44.Rel A B)
    (H : ∏ (x y : A), x = y → x = y) : ∏ (x y : B), x = y → x = y.
Proof. trocq_relation r in H as moved. exact moved. Defined.
Definition nested_map (A B C : Type) (e : A ≃ B) (f : A → C → A) : B → C → B.
Proof. trocq_path (ua e) using e in f as g. exact g. Defined.
Example nested_computes (A B C : Type) (e : A ≃ B) (f : A → C → A) :
  nested_map A B C e f = (fun b c => e (f (Equiv.inverse e b) c)) := refl _.
Definition fixed_fibers (A B C : Type) (D : C → Type) (e : A ≃ B)
    (f : ∏ c, D c → A) : ∏ c, D c → B.
Proof. trocq_path (ua e) using e in f as g. exact g. Defined.
Example fixed_fibers_compute (A B C : Type) (D : C → Type) (e : A ≃ B) (f : ∏ c, D c → A) :
  fixed_fibers A B C D e f = (fun c d => Equiv.map e (f c d)) := refl _.
Section RegisteredFibers.
  Context (A B : Type) (r : Param44.Rel A B) (F : A → Type) (G : B → Type).
  Context (move : ∏ (a : A) (b : B), r a b → F a → G b).
  Local Definition fiber_rule a b (h : r a b) := mkParam10 (move a b h).
  Trocq Use fiber_rule.
  Definition forward_section (f : ∏ a, F a) : ∏ b, G b.
  Proof. trocq_relation r in f as g. exact g. Defined.
  Example forward_section_computes (f : ∏ a, F a) (b : B) :
    forward_section f b = move (comap r b) b (comap_in_R r b _ (refl _)) (f (comap r b)) := refl _.
End RegisteredFibers.
Print Libraries.
