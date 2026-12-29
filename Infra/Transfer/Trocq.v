(** Native relational core. Datatype derivations are a separate build stage. *)
From Trocq Require Export Hierarchy Param Common Param_lemmas
  Param_arrow Param_Type Param_forall Param_prod Param_sigma Param_trans Param_paths TrocqLtac2 Relnm
  Param_Empty Param_bool Param_nat Param_sum Param_option Param_list Param_vector.
From Trocq Require Param_native.
Export Param_native.One.
Export HoTTNotations.NativePathNotation.

Trocq Use Param10_paths Param01_paths.
