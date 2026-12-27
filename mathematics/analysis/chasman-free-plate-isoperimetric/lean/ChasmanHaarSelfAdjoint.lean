import ChasmanHaarInversion

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Matrix
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1200000

lemma plate_weighted_function_memLp {d:ℕ}(w:PlateOG d→ℝ)(hw:Measurable w)
    {C:ℝ}(hC:0≤C)(hb:∀R,|w R|≤C)
    {F:(Fin d→ℝ)→ℝ}(hF:Measurable F)(hFL:MemLp F 2 (volume.restrict (actualOriginBall d))):
    MemLp (fun z:PlateOG d×(Fin d→ℝ)=>plateHaarRotF w F z.1 z.2) 2
      ((plateOGHaar d).prod (volume.restrict (actualOriginBall d))):=by
  let ν:=plateOGHaar d
  let μ:=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  have E:0≤∫x,F x^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  apply plate_family_product_memLp ν μ (plateHaarRotF w F) (plateHaarRotF_meas hw hF)
    (fun R=>(plate_ortho_memLp R⁻¹ hFL).const_mul (w R))
    (M:=C^2*(∫x,F x^2 ∂μ)) (mul_nonneg (sq_nonneg _) E)
  intro R
  unfold plateHaarRotF plateRotFun
  simp_rw [mul_pow]
  rw [integral_const_mul]
  have H:(∫x,F (plateOrthoEquiv R⁻¹ x)^2 ∂μ)=∫x,F x^2 ∂μ:=
    (plate_ortho_map_ball R⁻¹).integral_comp (plateOrthoEquiv R⁻¹).toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun x=>F x^2)
  rw [H]
  exact mul_le_mul_of_nonneg_right (by rw [←sq_abs (w R)];nlinarith [abs_nonneg (w R),hb R]) E

lemma plate_haar_rotated_pair_reverse {d:ℕ}
    (R:PlateOG d)(w:PlateOG d→ℝ)(F f:(Fin d→ℝ)→ℝ):
    plateBallPair (plateHaarRotF w F R) f=
      ∫x in actualOriginBall d,w R*f (plateOrthoEquiv R x)*F x:=by
  unfold plateBallPair plateHaarRotF plateRotFun
  let μ:=volume.restrict (actualOriginBall d)
  have E: (∫x,(w R*F (plateOrthoEquiv R⁻¹ (plateOrthoEquiv R x)))*f (plateOrthoEquiv R x) ∂μ)=
    ∫x,(w R*F (plateOrthoEquiv R⁻¹ x))*f x ∂μ:=
    (plate_ortho_map_ball R).integral_comp (plateOrthoEquiv R).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x=>(w R*F (plateOrthoEquiv R⁻¹ x))*f x)
  rw [←E]
  apply integral_congr_ae
  refine Eventually.of_forall (fun x=>?_)
  change w R*F (plateOrthoEquiv R⁻¹ (plateOrthoEquiv R x))*f (plateOrthoEquiv R x)=_
  rw [←plate_ortho_apply_mul,inv_mul_cancel]
  have hI:plateOrthoEquiv (1:PlateOG d) x=x:=by
    change (1:Matrix (Fin d) (Fin d) ℝ)*ᵥx=x
    exact Matrix.one_mulVec _
  rw [hI];ring

/-- Exact self-adjointness of a bounded real inversion-symmetric
orthogonal Haar weighting on the actual ball L² pairing. -/
theorem plate_haar_self_adjoint {d:ℕ}(w:PlateOG d→ℝ)(hw:Measurable w)
    {C:ℝ}(hC:0≤C)(hb:∀R,|w R|≤C)(hi:∀R,w R⁻¹=w R)
    {F f:(Fin d→ℝ)→ℝ}(hF:Measurable F)(hf:Measurable f)
    (hFL:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hfL:MemLp f 2 (volume.restrict (actualOriginBall d))):
    plateBallPair (plateHaarAvgF w F) f=plateBallPair F (plateHaarAvgF w f):=by
  let ν:=plateOGHaar d
  have L:=plate_weighted_function_memLp w hw hC hb hF hFL
  have L':=plate_weighted_function_memLp w hw hC hb hf hfL
  have E₁:plateBallPair (plateHaarAvgF w F) f=∫R,plateBallPair (plateHaarRotF w F R) f ∂ν:=
    (plate_ball_average_pair_integrable ν _ L f hfL).2
  have E₂:plateBallPair (plateHaarAvgF w f) F=∫R,plateBallPair (plateHaarRotF w f R) F ∂ν:=
    (plate_ball_average_pair_integrable ν _ L' F hFL).2
  rw [E₁,plate_ball_pair_comm F _,E₂]
  have H:= (plate_haar_inversion_preserving d).integral_comp (MeasurableEquiv.inv (PlateOG d)).measurableEmbedding
    (fun R=>plateBallPair (plateHaarRotF w f R) F)
  rw [←H]
  apply integral_congr_ae
  refine Eventually.of_forall (fun R=>?_)
  change plateBallPair (plateHaarRotF w F R) f=plateBallPair (plateHaarRotF w f R⁻¹) F
  rw [plate_haar_rotated_pair_reverse]
  unfold plateBallPair plateHaarRotF plateRotFun
  simp_rw [hi,inv_inv]

lemma plate_unweighted_radial_identity {d:ℕ}(f:ℝ→ℝ)(x:Fin d→ℝ):
    plateHaarAvgF (fun _:PlateOG d=>1) (fun y=>f (actualRadius y)) x=f (actualRadius x):=by
  unfold plateHaarAvgF plateProbabilityAverage plateHaarRotF plateRotFun
  simp_rw [one_mul,plate_ortho_radius,integral_const,measureReal_univ_eq_one,one_smul]

#print axioms plate_weighted_function_memLp
#print axioms plate_haar_self_adjoint
#print axioms plate_unweighted_radial_identity
end
end ChasmanFreePlate
