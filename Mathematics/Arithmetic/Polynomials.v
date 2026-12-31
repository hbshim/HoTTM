(** Formal polynomials, stored in increasing order of exponent. *)
From HoTTM.Mathematics.Arithmetic Require Export Integers.

Declare Scope polynomial_scope.
Delimit Scope polynomial_scope with poly.

Module Polynomial.
  Import Integer (Nonzero, signed).
  Local Open Scope integer_scope.

  (** A nonempty sequence ends in a nonzero coefficient. All earlier
      coefficients, including the constant term, may vanish. *)
  Inductive Terms : Type :=
  | last : Nonzero → Terms
  | lower : ℤ → Terms → Terms.

  Inductive Polynomial : Type :=
  | zero : Polynomial
  | terms : Terms → Polynomial.

  Notation "'ℤ' [ 'X' ]" := Polynomial (format "ℤ [ X ]") : type_scope.
  Bind Scope polynomial_scope with Polynomial.

  (** [cons a p] is a + X p. Only zero at the high end disappears. *)
  (** @math [3.4.10] Write $a+Xp$. Constant term first. *)
  Definition cons (a : ℤ) (p : ℤ[X]) : ℤ[X].
  Proof.
    destruct p as [|t].
    - destruct a as [|c].
      + exact zero.
      + exact (terms (last c)).
    - exact (terms (lower a t)).
  Defined.

  Definition constant (a : ℤ) := cons a zero.
  Coercion constant : Integer.Integer >-> Polynomial.

  Definition one : ℤ[X] := constant 1.
  Definition X := cons 0 one.

  Definition head (p : ℤ[X]) : ℤ.
  Proof.
    destruct p as [|[c|a t]].
    - exact 0.
    - exact (signed c).
    - exact a.
  Defined.

  Definition tail (p : ℤ[X]) : ℤ[X].
  Proof.
    destruct p as [|[c|a t]].
    - exact zero.
    - exact zero.
    - exact (terms t).
  Defined.

  Definition coeff (p : ℤ[X]) (n : ℕ) : ℤ :=
    Nat.Nat_rect (λ _ ↦ ℤ[X] → ℤ) head (λ _ f q ↦ f (tail q)) n p.

  (** Induction on the mathematical presentation. For the last coefficient
      use the step at the zero polynomial, with its supplied base case. *)
  Definition rect (P : ℤ[X] → Type) (base : P zero)
    (step : ∏ (a : ℤ) (p : ℤ[X]), P p → P (cons a p)) (p : ℤ[X]) : P p.
  Proof.
    destruct p as [|t].
    - exact base.
    - elim t using Terms_rect.
      + intro c. exact (step (signed c) zero base).
      + intros a s ih. exact (step a (terms s) ih).
  Defined.

  Definition fold {A : Type} (base : A) (step : ℤ → A → A) : ℤ[X] → A :=
    rect (λ _ ↦ A) base (λ a _ ↦ step a).

  Definition add (p : ℤ[X]) : ℤ[X] → ℤ[X] :=
    fold (id ℤ[X]) (λ a recur q ↦ cons (a + head q)%Z (recur (tail q))) p.

  (** Apply [f] to the stored coefficients. This agrees at every index
      with applying [f] to the infinite zero extension when [f 0 = 0]. *)
  Definition map (f : ℤ → ℤ) : ℤ[X] → ℤ[X] :=
    fold zero (λ a ↦ cons (f a)).

  Definition neg := map Integer.neg.
  Definition sub (p q : ℤ[X]) := add p (neg q).
  Definition scale (a : ℤ) := map (Integer.mul a).

  (** (a + X p) q = a q + X (p q). *)
  Definition mul (p q : ℤ[X]) : ℤ[X] :=
    fold zero (λ a r ↦ add (scale a q) (cons 0 r)) p.

  Definition pow (p : ℤ[X]) : ℕ → ℤ[X] :=
    Nat.Nat_rect (λ _ ↦ ℤ[X]) one (λ _ q ↦ mul p q).

  Definition eval (p : ℤ[X]) (x : ℤ) : ℤ :=
    fold 0%Z (λ a b ↦ (a + x * b)%Z) p.

  Module Numerals.
    Import RocqNumberBridge (num_int).
    Definition read (d : num_int) := constant (Integer.Numerals.read d).

    (** Only constants have a numeral. Never print a nonconstant polynomial
        as its constant term. *)
    Definition write (p : ℤ[X]) : option num_int :=
      match p with
      | zero => Some (Integer.Numerals.write 0)
      | terms (last c) => Some (Integer.Numerals.write (signed c))
      | terms (lower _ _) => None
      end.
  End Numerals.

  (** The bridge defines [option] under [-noinit]. Rocq needs its identity
      locally to recognize an optional printer at registration time. *)
  Local Register RocqNumberBridge.option as core.option.type.
  Number Notation Polynomial Numerals.read Numerals.write : polynomial_scope.
  Infix "+" := add : polynomial_scope.
  Infix "-" := sub : polynomial_scope.
  Notation "- p" := (neg p) : polynomial_scope.
  Infix "*" := mul : polynomial_scope.
  Notation "p ^ n" := (pow p n%_nat) : polynomial_scope.
  Notation "'⟦' a ; .. ; b '⟧'" :=
    (cons a%_Z .. (cons b%_Z zero) ..) : polynomial_scope.

  (** In a normal form the last slot has type [Nonzero]. Give that slot
      the same decimal spelling as a signed coefficient. The input notation
      above always takes integers, so trailing zeros are accepted. *)
  Coercion signed : Nonzero >-> Integer.Integer.
  Declare Scope leading_coefficient_scope.
  Delimit Scope leading_coefficient_scope with lead.
  Bind Scope leading_coefficient_scope with Nonzero.

  Definition read_leading (d : RocqNumberBridge.num_int) : option Nonzero :=
    match Integer.Numerals.read d with
    | Integer.zero => None
    | signed c => Some c
    end.
  Definition write_leading (c : Nonzero) := Integer.Numerals.write (signed c).
  Number Notation Nonzero read_leading write_leading : leading_coefficient_scope.
  Notation "'⟦' a ; .. ; b ; c '⟧'" :=
    (terms (lower a%_Z .. (lower b%_Z (last c%_lead)) ..))
    (only printing) : polynomial_scope.

  Local Open Scope polynomial_scope.

  (** Decomposition and formal equality. *)
  Theorem head_cons (a : ℤ) (p : ℤ[X]) : head (cons a p) = a.
  Proof.
    destruct p as [|t].
    - destruct a. exact (refl _). exact (refl _).
    - exact (refl _).
  Defined.

  Theorem tail_cons (a : ℤ) (p : ℤ[X]) : tail (cons a p) = p.
  Proof.
    destruct p as [|t].
    - destruct a. exact (refl _). exact (refl _).
    - exact (refl _).
  Defined.

  Theorem cons_head_tail (p : ℤ[X]) : cons (head p) (tail p) = p.
  Proof.
    destruct p as [|[c|a t]].
    - exact (refl _).
    - exact (refl _).
    - exact (refl _).
  Defined.

  Theorem coeff_zero (n : ℕ) : coeff 0 n = 0%Z.
  Proof. elim n. exact (refl _). intros k ih. exact ih. Defined.

  Definition coeff_cons_succ (a : ℤ) (p : ℤ[X]) (n : ℕ) :
    coeff (cons a p) (Nat.succ n) = coeff p n :=
    ap (λ q ↦ coeff q n) (tail_cons a p).

  Theorem eq_zero (p : ℤ[X]) : (∏ n, coeff p n = 0%Z) → p = 0.
  Proof.
    elim p using rect.
    - intro h. exact (refl _).
    - intros a r ih h.
      pose (e := ((head_cons a r)⁻¹ · h 0%nat)%_eq).
      pose (u := ih (λ n ↦ ((coeff_cons_succ a r n)⁻¹ · h (Nat.succ n))%_eq)).
      exact (ap (λ c ↦ cons c r) e · ap (cons 0) u)%_eq.
  Defined.

  Theorem ext (p q : ℤ[X]) : (∏ n, coeff p n = coeff q n) → p = q.
  Proof.
    revert q. elim p using rect.
    - intros q h.
      exact (eq_zero q (λ n ↦ ((h n)⁻¹ · coeff_zero n)%_eq))⁻¹%_eq.
    - intros a r ih q h.
      pose (e := ((head_cons a r)⁻¹ · h 0%nat)%_eq).
      pose (u := ih (tail q) (λ n ↦ ((coeff_cons_succ a r n)⁻¹ · h (Nat.succ n))%_eq)).
      exact (ap (λ c ↦ cons c r) e · ap (cons (head q)) u · cons_head_tail q)%_eq.
  Defined.

  (** @math [3.4.20] Compare the coefficients, including the implicit trailing zeros. *)
  Definition eq_iff_coeff (p q : ℤ[X]) :
    (p = q) ↔ (∏ n, coeff p n = coeff q n) :=
    ((λ e n ↦ ap (λ r ↦ coeff r n) e), ext p q).

  Definition constant_injective (a b : ℤ) (e : constant a = constant b) : a = b :=
    ((head_cons a 0)⁻¹ · ap head e · head_cons b 0)%_eq.

  (** The one exceptional input to [cons] is [cons 0 0]. A fold obeys
      its step equation on every presentation if it respects that case. *)
  Theorem fold_cons {A : Type} (base : A) (step : ℤ → A → A)
    (e : step 0%Z base = base) (a : ℤ) (p : ℤ[X]) :
    fold base step (cons a p) = step a (fold base step p).
  Proof.
    destruct p as [|t].
    - destruct a as [|c].
      + exact e⁻¹%_eq.
      + exact (refl _).
    - exact (refl _).
  Defined.

  (** @math [3.4.30] Horner’s step, $a+x p(x)$. *)
  Definition eval_cons (a : ℤ) (p : ℤ[X]) (x : ℤ) :
    eval (cons a p) x = (a + x * eval p x)%Z :=
    fold_cons 0%Z (λ b y ↦ (b + x * y)%Z) (Integer.mul_zero x) a p.

  Theorem eval_constant (a x : ℤ) : eval (constant a) x = a.
  Proof.
    exact (eval_cons a 0 x · ap (Integer.add a) (Integer.mul_zero x)
           · Integer.add_zero a)%_eq.
  Defined.

  Theorem add_cons (a : ℤ) (p q : ℤ[X]) :
    cons a p + q = cons (a + head q)%Z (p + tail q).
  Proof.
    destruct p as [|t].
    - destruct a as [|c].
      + exact (cons_head_tail q)⁻¹%_eq.
      + exact (refl _).
    - exact (refl _).
  Defined.

  Theorem coeff_add (p q : ℤ[X]) (n : ℕ) :
    coeff (p + q) n = (coeff p n + coeff q n)%Z.
  Proof.
    revert q n. elim p using rect.
    - intros q n. rewrite (coeff_zero n). exact (refl _).
    - intros a r ih q n. rewrite (add_cons a r q).
      destruct n as [|k].
      + change (head (cons (a + head q)%Z (r + tail q)) = (head (cons a r) + head q)%Z).
        rewrite (head_cons a r). exact (head_cons _ _).
      + rewrite (coeff_cons_succ a r k).
        exact (coeff_cons_succ _ _ k · ih (tail q) k)%_eq.
  Defined.

  Theorem add_zero (p : ℤ[X]) : p + 0 = p.
  Proof.
    apply ext. intro n. rewrite (coeff_add p 0 n), (coeff_zero n).
    exact (Integer.add_zero _).
  Defined.

  Definition map_cons (f : ℤ → ℤ) (e : f 0%Z = 0%Z) (a : ℤ) (p : ℤ[X]) :
    map f (cons a p) = cons (f a) (map f p) :=
    fold_cons zero (λ b ↦ cons (f b)) (ap constant e) a p.

  Theorem coeff_map (f : ℤ → ℤ) (e : f 0%Z = 0%Z) (p : ℤ[X]) (n : ℕ) :
    coeff (map f p) n = f (coeff p n).
  Proof.
    revert n. elim p using rect.
    - intro n. exact (coeff_zero n · e⁻¹ · ap f (coeff_zero n)⁻¹%_eq)%_eq.
    - intros a r ih n. rewrite (map_cons f e a r).
      destruct n as [|k].
      + exact (head_cons (f a) (map f r) · ap f (head_cons a r)⁻¹%_eq)%_eq.
      + exact (coeff_cons_succ _ _ k · ih k · ap f (coeff_cons_succ a r k)⁻¹%_eq)%_eq.
  Defined.

  Definition coeff_neg (p : ℤ[X]) (n : ℕ) :
    coeff (-p) n = (- coeff p n)%Z :=
    coeff_map Integer.neg (refl _) p n.

  Definition coeff_sub (p q : ℤ[X]) (n : ℕ) :
    coeff (p - q) n = (coeff p n - coeff q n)%Z :=
    (coeff_add p (-q) n · ap (Integer.add (coeff p n)) (coeff_neg q n))%_eq.

  Theorem sub_self (p : ℤ[X]) : p - p = 0.
  Proof.
    apply eq_zero. intro n.
    exact (coeff_sub p p n · Integer.sub_self (coeff p n))%_eq.
  Defined.

  Definition coeff_scale (a : ℤ) (p : ℤ[X]) (n : ℕ) :
    coeff (scale a p) n = (a * coeff p n)%Z :=
    coeff_map (Integer.mul a) (Integer.mul_zero a) p n.

  Theorem scale_zero_left (q : ℤ[X]) : scale 0 q = 0.
  Proof. apply eq_zero. intro n. exact (coeff_scale 0 q n). Defined.

  Theorem mul_cons (a : ℤ) (p q : ℤ[X]) :
    cons a p * q = scale a q + cons 0 (p * q).
  Proof.
    apply (fold_cons zero (λ b r ↦ scale b q + cons 0 r)).
    rewrite (scale_zero_left q). exact (refl _).
  Defined.

  (** @math [3.4.40] Split one factor at its constant term to compute a product. *)
  Definition mul_head_tail (p q : ℤ[X]) :
    p * q = scale (head p) q + cons 0 (tail p * q) :=
    (ap (λ r ↦ r * q) (cons_head_tail p)⁻¹%_eq · mul_cons (head p) (tail p) q)%_eq.

  (** The constant coefficient and the recursive convolution step. *)
  Theorem coeff_mul_zero (p q : ℤ[X]) :
    coeff (p * q) 0 = (coeff p 0 * coeff q 0)%Z.
  Proof.
    rewrite (mul_head_tail p q), (coeff_add _ _ 0).
    rewrite (coeff_scale _ _ 0).
    change ((head p * head q + head (cons 0 (tail p * q)))%Z = (head p * head q)%Z).
    rewrite (head_cons 0 (tail p * q)). exact (Integer.add_zero _).
  Defined.

  (** @math [3.4.50] Split the next coefficient into the constant-term contribution and the tail. *)
  Theorem coeff_mul_succ (p q : ℤ[X]) (n : ℕ) :
    coeff (p * q) (Nat.succ n) =
    (coeff p 0 * coeff q (Nat.succ n) + coeff (tail p * q)%poly n)%Z.
  Proof.
    rewrite (mul_head_tail p q), (coeff_add _ _ (Nat.succ n)).
    rewrite (coeff_scale _ _ (Nat.succ n)), (coeff_cons_succ 0 (tail p * q) n).
    exact (refl _).
  Defined.

  (** Coercion of coefficients commutes with the operations. *)
  Theorem constant_add (a b : ℤ) : constant (a + b) = (a + b)%poly.
  Proof.
    rhs (cons (a + head (constant b))%Z (0 + tail (constant b))).
    { exact (add_cons a 0 (constant b))⁻¹%_eq. }
    unfold constant. rewrite (head_cons b 0), (tail_cons b 0). exact (refl _).
  Defined.

  Definition constant_neg (a : ℤ) : constant (-a) = (-a)%poly :=
    (map_cons Integer.neg (refl _) a 0)⁻¹%_eq.

  Definition constant_sub (a b : ℤ) : constant (a - b) = (a - b)%poly :=
    (constant_add a (-b) · ap (add (constant a)) (constant_neg b))%_eq.

  Theorem constant_mul (a b : ℤ) : constant (a * b) = (a * b)%poly.
  Proof.
    rhs (scale a (constant b) + cons 0 (0 * constant b)).
    { exact (mul_cons a 0 (constant b))⁻¹%_eq. }
    change (constant (a * b) = scale a (constant b) + 0).
    rewrite (add_zero _).
    exact (map_cons (Integer.mul a) (Integer.mul_zero a) b 0)⁻¹%_eq.
  Defined.

  Theorem constant_pow (a : ℤ) (n : ℕ) : constant (a ^ n) = (a ^ n)%poly.
  Proof.
    elim n.
    - exact (refl _).
    - intros k ih.
      exact (constant_mul a (a ^ k) · ap (mul (constant a)) ih)%_eq.
  Defined.
  Derive Branches Terms.
  Derive Branches Polynomial.
End Polynomial.

Export (notations, coercions) Polynomial.
Export Polynomial (X, coeff, eval).
