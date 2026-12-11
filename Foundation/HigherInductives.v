(** Standard higher inductive objects in the mathematical namespace. *)
From HoTTM.HIT Require Export Higher.
From HoTTM.HIT Require Standard.

Module Circle := Standard.Circle_HIT.
Module Coequalizer := Standard.Coequalizer.
Module Pushout := Standard.Pushout.

Export Standard.Interval_HIT (Interval, i0, i1, seg,
  Interval_rect, Interval_rect_beta_i0, Interval_rect_beta_i1, Interval_rect_beta_seg,
  Interval_ind, Interval_ind_beta_i0, Interval_ind_beta_i1, Interval_ind_beta_seg,
  Interval_rec, Interval_rec_beta_i0, Interval_rec_beta_i1, Interval_rec_beta_seg).
Export Circle (Circle,
  Circle_rect, Circle_rect_beta_base, Circle_rect_beta_loop,
  Circle_ind, Circle_ind_beta_base, Circle_ind_beta_loop,
  Circle_rec, Circle_rec_beta_base, Circle_rec_beta_loop).
Export Standard.Suspension_HIT (Suspension, north, south, merid,
  Suspension_rect, Suspension_rect_beta_north, Suspension_rect_beta_south, Suspension_rect_beta_merid,
  Suspension_ind, Suspension_ind_beta_north, Suspension_ind_beta_south, Suspension_ind_beta_merid,
  Suspension_rec, Suspension_rec_beta_north, Suspension_rec_beta_south, Suspension_rec_beta_merid).
Export Coequalizer (Coequalizer).
Export Pushout (Pushout).
