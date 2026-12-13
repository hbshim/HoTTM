(** Resolve HoTTM declarations in the current proof environment and recognize applications of equality. *)
From Ltac2 Require Export Ltac2.
From Ltac2 Require Import Printf.

Ltac2 equality id := [@HoTTM; @Foundation; @Equality; id].
Ltac2 eq_op id := [@HoTTM; @Foundation; @Equality; @Eq; id].
Ltac2 equivalence id := [@HoTTM; @Foundation; @Equivalence; id].

Ltac2 unavailable path :=
  fprintf "Unavailable declaration: %s." (String.concat "." (List.map Ident.to_string path)).

Ltac2 missing path := Control.zero (Tactic_failure (Some (unavailable path))).

Ltac2 require_ref path :=
  match Env.get path with
  | Some r => r
  | None => missing path
  end.

Ltac2 term path := Env.instantiate (require_ref path).

(* Constr.equal compares canonical global names (including module aliases).
   Give the comparison head the same universe instance: only its name is
   being compared. Never typecheck or return this synthetic head. *)
Ltac2 application ref t :=
  let (head, args) := Constr.decompose_app_list t in
  let same kind := Constr.equal head (Constr.Unsafe.make kind) in
  let matches := match (ref, Constr.Unsafe.kind head) with
    | (Std.IndRef i, Constr.Unsafe.Ind _ u) => same (Constr.Unsafe.Ind i u)
    | (Std.ConstRef c, Constr.Unsafe.Constant _ u) => same (Constr.Unsafe.Constant c u)
    | (Std.ConstructRef c, Constr.Unsafe.Constructor _ u) => same (Constr.Unsafe.Constructor c u)
    | _ => false
    end in
  if matches then Some (head, args) else None.

Ltac2 equality_goal () :=
  let eq := require_ref (equality @eq) in
  match application eq (Control.goal ()) with
  | Some (head, [ty; x; y]) => (head, ty, x, y)
  | _ => Control.zero Match_failure
  end.
