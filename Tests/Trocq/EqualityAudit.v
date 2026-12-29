Require HoTTM.Foundation.Equivalence.
From Trocq Require Import Trocq TypeWitness RelPaths Param_Prop.
From Trocq Require Param_prod Param_sum Param_bool Param_nat Param_Empty Param_option.

Check (fun (A : Type) (x y : A) (p : x = y) => p : @Equality.eq A x y).

Trocq Check Isolation.
Fail Require Corelib.Init.Logic.
Fail Trocq Audit id_Param44 HoTTM.Foundation.Equivalence.ua.
Trocq Audit Map2a.Has HoTTM.Foundation.Equality.eq.
Trocq Audit Map2b.Has HoTTM.Foundation.Equality.eq.
Trocq Audit Map3.Has HoTTM.Foundation.Equality.eq.
Trocq Audit Map4.Has HoTTM.Foundation.Equality.eq.
Trocq Audit id_Param44 HoTTM.Foundation.Equality.eq.
Trocq Audit flip_arguments HoTTM.Foundation.PointwiseEquality.PointwiseEquality.RightInverse.RightInverse.
