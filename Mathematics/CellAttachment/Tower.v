(** The specified seam is on every input, in the orientation step x = x.
    A point model works because the seam method supplies the successor law.
    The comparison on that law itself is kept in the computation statement. *)
From HoTTM.Foundation Require Import BasicHigherInductiveTypes.
Definition Tower := One.
Definition origin : Tower := One.pt.
Definition step : Tower → Tower := id Tower.
Definition seam (x : Tower) : step x = x := refl x.
Section TowerRules.
  Context (P : Tower → Type) (b : P origin) (s : ∏ x, P x → P (step x))
    (d : ∏ x (u : P x), Sig.lift P (seam x) (s x u) u).
  Definition section : ∏ x, P x := One.One_rect P b.
  Definition beta_origin : section origin = b := refl _.
  Definition beta_step (x : Tower) : section (step x) = s x (section x) := (d x (section x))⁻¹%_eq.
  Definition beta_seam (x : Tower) :
    transport (λ w ↦ Sig.lift P (seam x) w (section x)) (beta_step x)
      (apd section (seam x)) = d x (section x).
  Proof.
    pose (cancel := λ (a : P x) (e : a = section x) ↦
      transport (λ w ↦ w = section x) e⁻¹%_eq (refl (section x)) = e).
    assert (law : ∏ a e, cancel a e).
    { intros a e. elim e using eq_cod_rect. exact (refl _). }
    exact (law _ (d x (section x))).
  Defined.
End TowerRules.

(** In a constant family the identifying path still changes the source
    endpoint. Keep that correction in the ordinary computation law. *)
Section Maps.
  Context (Y : Type) (b : Y) (s : Tower → Y → Y)
    (d : ∏ x u, s x u = u).
  Definition run := section (λ _ ↦ Y) b.
  Definition run_step (x : Tower) : run (step x) = s x (run x) := beta_step (λ _ ↦ Y) b s d x.
  Definition run_seam (x : Tower) :
    transport (λ w ↦ w = run x) (run_step x) (ap run (seam x)) = d x (run x) :=
    beta_seam (λ _ ↦ Y) b s d x.
End Maps.

Definition eliminate (P : Tower → Type) (b : P origin)
  (s : ∏ x, P x → P (step x)) (_ : ∏ x (u : P x), Sig.lift P (seam x) (s x u) u) :=
  section P b.
Definition recurse (Y : Type) (b : Y) (s : Tower → Y → Y) (_ : ∏ x u, s x u = u) :=
  run Y b.
