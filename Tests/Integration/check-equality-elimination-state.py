"""Compare Rocq's proof-state displays across equality and concatenation probes."""

import difflib
import os
from pathlib import Path
import subprocess
import tempfile


def snapshot(label):
    return f"""printf "BEGIN {label}".
  Show. Show Proof. Show Existentials. Show Universes.
  printf "END {label}"."""


def contents(output, label):
    start = f"BEGIN {label}\n"
    end = f"END {label}\n"
    if output.count(start) != 1 or output.count(end) != 1:
        raise ValueError(f"Missing or repeated snapshot {label}")
    return output.split(start, 1)[1].split(end, 1)[0]


def main():
    build = Path(os.environ["DUNE_BUILD_DIR"]) / "default"
    proof_names = ("based_tactic", "ending_tactic", "cancel_both", "cancel_hyp", "complete",
                   "empty_middle_hyp", "nested", "compound_left", "compound_right", "under_inverse",
                   "higher_cancel", "higher_simplify", "cancel_one_level", "simplify_one_level")
    checks = "\n".join(f"Print Assumptions Concatenation.{name}." for name in proof_names)
    proof = f"""From HoTTM.Foundation Require Import Equality.
From HoTTM.Infra Require Import Tactics.
From Ltac2 Require Import Printf.
Set Printing Universes.
Goal ∏ (A : Type) (x y : A) (p : x = y) (P : ∏ z : A, x = z → Type)
  (b : P x (refl x)), A × (P y p × (x = y)).
  intros A x y p P b.
  refine '(@Sig.pair A (fun _ => P y p × (x = y)) _
            (@Sig.pair (P y p) (fun _ => x = y) _ _)).
  1: Control.shelve ().
  {snapshot("before unique")}
  eq_elim? p.
  {snapshot("after unique")}
  eq_elim p. exact b. cbn beta.
  {snapshot("before ambiguous")}
  eq_elim? p. Fail eq_elim p.
  {snapshot("after ambiguous")}
  exact p. Unshelve. exact x.
Defined.
Goal ∏ (A : Type) (x y z : A) (p : x=y) (q r : y=z)
  (k : q=r) (h : (p · q)%_eq = (p · r)%_eq),
  A × ((p · q)%_eq = (p · r)%_eq).
  intros A x y z p q r k h. refine '(@Sig.pair _ (fun _ => _) _ _).
  1: Control.shelve ().
  {snapshot("before boundaries")}
  cancel_concat?. cancel_concat? in h.
  {snapshot("after boundaries")}
  cancel_concat in h. cancel_concat. exact h. Unshelve. exact x.
Defined.
Goal ∏ (A : Type) (x y z : A) (p : x=y) (q : y=z),
  A × ((p⁻¹ · (p · q))%_eq = q).
  intros A x y z p q. refine '(@Sig.pair _ (fun _ => _) _ _).
  1: Control.shelve ().
  {snapshot("before reductions")}
  simplify_concat?.
  {snapshot("after reductions")}
  simplify_concat. exact (refl _). Unshelve. exact x.
Defined.
Goal ∏ (A : Type) (x : A) (p q r : x=x) (k : (p · q)%_eq = (p · r)%_eq),
  ∑ u : x=x, (u · q)%_eq = (p · r)%_eq.
  intros A x p q r k. refine '(@Sig.pair _ _ _ _).
  1: Control.shelve ().
  {snapshot("before rigid cancellation")}
  cancel_concat?. Fail cancel_concat.
  {snapshot("after rigid cancellation")}
  Unshelve. 2: exact p. exact k.
Defined.
Goal ∏ (A : Type) (x y : A) (p : x=y), ∑ q : x=y, (q⁻¹ · p)%_eq = refl y.
  intros A x y p. refine '(@Sig.pair _ _ _ _).
  1: Control.shelve ().
  {snapshot("before rigid simplification")}
  simplify_concat?. Fail simplify_concat.
  {snapshot("after rigid simplification")}
  Unshelve. 2: exact p. exact (Eq.linv p).
Defined.
From HoTTM.Tests.Integration Require Concatenation.
Goal Type.
  printf "BEGIN kernel assumptions".
{checks}
  printf "END kernel assumptions".
Abort.
"""
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(tmp) / "State.v"
        script.write_text(proof, encoding="utf-8")
        paths = ["-Q", build / "Foundation", "HoTTM.Foundation",
                 "-Q", build / "Infra", "HoTTM.Infra",
                 "-Q", build / "Infra/Core", "HoTTM.Infra",
                 "-Q", build / "Tests/Integration", "HoTTM.Tests.Integration"]
        result = subprocess.run(["rocq", "repl", "-q", "-noinit", "-batch", *paths, "-l", script],
                                stdout=subprocess.PIPE, text=True, check=True)
        subprocess.run(["rocq", "check", "-silent", *paths, "HoTTM.Tests.Integration.Concatenation"],
                       check=True)
    assumptions = contents(result.stdout, "kernel assumptions").splitlines()
    if assumptions != ["Closed under the global context"] * len(proof_names):
        raise AssertionError(f"Unexpected concatenation proof assumptions: {assumptions}")
    for fragment in ("Common prefix: [p]", "Residual equality:", "Cancel inverse followed by p",
                     "No common boundary factors.", "already simplified"):
        if fragment not in result.stdout:
            raise AssertionError(f"Missing concatenation diagnostic: {fragment}")
    for case in ("unique", "ambiguous", "boundaries", "reductions", "rigid cancellation", "rigid simplification"):
        before = contents(result.stdout, f"before {case}")
        after = contents(result.stdout, f"after {case}")
        if before != after:
            diff = difflib.unified_diff(before.splitlines(True), after.splitlines(True),
                                        fromfile="before", tofile="after")
            raise AssertionError("".join(diff))
    print("Equality and concatenation probes preserved goals, proof terms, existentials, shelves and universes. All audited concatenation proofs are closed.")


if __name__ == "__main__":
    main()
