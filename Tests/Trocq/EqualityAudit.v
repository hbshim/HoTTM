Require HoTTM.Foundation.Equivalence.
From Trocq Require Import Trocq TypeWitness RelPaths Param_Prop.
From Trocq Require Param_prod Param_sum Param_bool Param_nat Param_Empty Param_option.

Check (fun (A : Type) (x y : A) (p : x = y) => p : @Equality.eq A x y).

(* Check the types and bodies of kernel declarations, including opaque proofs.
   For a single declaration the optional arguments must occur directly in it.
   This distinguishes a selected rule from a weakening. *)
Elpi Command audit_paths.
Elpi Accumulate lp:{{
  pred check-paths i:gref.
  check-paths Root :-
    coq.env.transitive-dependencies Root _ Closure,
    std.forall ["Corelib.Init.Logic.eq", "Corelib.Init.Logic.eq_refl"] (s\ sigma Old\
      coq.locate s Old,
      if (Root = Old ; coq.gref.set.mem Old Closure)
        (coq.error Root "uses" s) true).

  pred check-item i:module-item.
  check-item (gref GR) :- check-paths GR.
  check-item (submodule _ Items) :- std.forall Items check-item.

  main [str "modules" | Names] :- !, std.forall Names (arg\ sigma Name MP Items\
    arg = str Name, coq.locate-module Name MP, coq.env.module MP Items,
    std.forall Items check-item).
  main [str Name | Expected] :- std.do! [
    coq.locate Name Root, check-paths Root,
    coq.env.dependencies Root _ Direct,
    std.forall Expected (arg\ sigma Id Ref\ arg = str Id, coq.locate Id Ref,
      if (coq.gref.set.mem Ref Direct) true (coq.error Name "does not reference" Id))
  ].
}}.

Fail Elpi audit_paths "Corelib.Init.Logic.f_equal".
Elpi audit_paths "modules" "Trocq.Stdlib" "Trocq.Hierarchy" "Trocq.Common" "Trocq.Param_lemmas"
  "Trocq.Param_Prop" "Trocq.Param_Type" "Trocq.Param" "Trocq.TypeWitness" "Trocq.RelPaths"
  "Trocq.Param_arrow" "Trocq.Param_forall" "Trocq.generic.Param_paths" "Trocq.generic.Param_trans"
  "Trocq.generic.Param_sigma" "Trocq.generic.Param_vector" "Trocq.generic.Param_Empty"
  "Trocq.generic.Param_bool" "Trocq.generic.Param_nat" "Trocq.generic.Param_list"
  "Trocq.generic.Param_option" "Trocq.generic.Param_prod" "Trocq.generic.Param_sum".
Elpi audit_paths "Map2a.Has" "HoTTM.Foundation.Equality.eq".
Elpi audit_paths "Map2b.Has" "HoTTM.Foundation.Equality.eq".
Elpi audit_paths "Map3.Has" "HoTTM.Foundation.Equality.eq".
Elpi audit_paths "Map4.Has" "HoTTM.Foundation.Equality.eq".
Elpi audit_paths "id_Param44" "HoTTM.Foundation.Equality.eq".
Elpi audit_paths "flip_arguments" "HoTTM.Foundation.PointwiseEquality.PointwiseEquality.RightInverse.RightInverse".
