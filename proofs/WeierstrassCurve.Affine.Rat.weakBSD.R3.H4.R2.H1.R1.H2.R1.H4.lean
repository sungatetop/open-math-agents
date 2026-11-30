import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1.H4 := by
  intro a c _ ha s hs
  apply LSeriesSummable_of_le_const_mul_rpow hs
  exact ⟨c, fun n _ => by convert ha n using 1 <;> norm_num [Real.rpow_natCast]⟩
