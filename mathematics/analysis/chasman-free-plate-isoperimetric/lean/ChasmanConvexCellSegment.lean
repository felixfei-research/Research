import ChasmanConvexCellContraction

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 3000000

lemma plate_cell_slope_sq {d:ℕ} {F:(Fin d→ℝ)→ℝ} {δ:ℝ}
    {x y:Fin d→ℝ} (hδ:0≤δ) (hxy:actualRadius (y-x)≤δ) (t:ℝ):
    (plateLineSlope F x y t)^2≤δ^2*plateGradientEnergy F (plateSegment x y t):=by
  have Hsum:(∑ i:Fin d,((y-x) i)^2)≤δ^2:=by
    rw [←actual_radius_sq (y-x)]
    nlinarith only [hxy,actual_radius_nonneg (y-x),hδ]
  unfold plateLineSlope
  rw [plate_fderiv_coord_sum]
  have H:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset (Fin d))
    (fun j=>(y-x) j) (fun j=>platePartial F j (plateSegment x y t))
  exact H.trans (mul_le_mul_of_nonneg_right Hsum (plateGradientEnergy_nonneg F _))

/-- Jensen on an interval of length one half, obtained by integrating
the square of g minus twice its integral. -/
private lemma cell_half_interval_square (g:ℝ→ℝ) (hg:Continuous g):
    (∫ t in Ioc (0:ℝ) (1/2),g t)^2≤
      (1/2)*(∫ t in Ioc (0:ℝ) (1/2),(g t)^2):=by
  let μ:Measure ℝ := volume.restrict (Ioc 0 (1/2))
  let m:=∫ t,g t ∂μ
  have hi:Integrable g μ:=(hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hsq:Integrable (fun t=>(g t)^2) μ:=((hg.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hc:Integrable (fun _:ℝ=>4*m^2) μ:=integrable_const _
  have H:0≤∫ t,(g t-2*m)^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  have E:(fun t:ℝ=>(g t-2*m)^2)=fun t=>(g t)^2-(4*m)*g t+4*m^2:=by funext t;ring
  rw [E] at H
  change 0≤∫ t,((fun t=>g t^2)-(fun t=>4*m*g t)) t+(fun _:ℝ=>4*m^2) t ∂μ at H
  rw [integral_add (hsq.sub (hi.const_mul _)) hc] at H
  simp only [Pi.sub_apply] at H
  rw [integral_sub hsq (hi.const_mul _),integral_const_mul,integral_const] at H
  have hvol:μ.real univ=1/2:=by
    dsimp [μ]; rw [measureReal_restrict_apply_univ,Measure.real_def,Real.volume_Ioc]
    norm_num
  rw [hvol,smul_eq_mul] at H
  change m^2≤(1/2)*(∫ t,(g t)^2 ∂μ)
  nlinarith only [H]

/-- A single half segment costs at most twice the actual squared
gradient integral along it; no pointwise Euclidean Lipschitz estimate
or global support assumption. -/
theorem smooth_cell_half_segment_bound {d:ℕ} {F:(Fin d→ℝ)→ℝ} (hF:ContDiff ℝ 1 F)
    {δ:ℝ} (hδ:0≤δ) {x y:Fin d→ℝ}
    (hxy:actualRadius (y-x)≤δ):
    (F (plateSegment x y (1/2))-F x)^2≤
      (δ^2/2)*(∫ t in Ioc (0:ℝ) (1/2),plateGradientEnergy F (plateSegment x y t)):=by
  let g:=plateLineSlope F x y
  have hg:Continuous g:=plate_lineSlope_continuous hF x y
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _=>plate_segment_derivative hF x y t) (hg.intervalIntegrable (0:ℝ) (1/2))
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2)] at H
  have h0:plateSegment x y 0=x:=by simp [plateSegment]
  rw [h0] at H
  have hJ:=cell_half_interval_square g hg
  rw [H] at hJ
  have hC:Continuous (fun t=>plateGradientEnergy F (plateSegment x y t)):=
    (plateGradientEnergy_continuous hF).comp (plate_segment_continuous x y)
  have hsq:IntegrableOn (fun t=>g t^2) (Ioc (0:ℝ) (1/2)) volume:=
    ((hg.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hE:IntegrableOn (fun t=>δ^2*plateGradientEnergy F (plateSegment x y t)) (Ioc (0:ℝ) (1/2)) volume:=
    (((continuous_const.mul hC).continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have Hm:=integral_mono hsq hE (fun t=>plate_cell_slope_sq hδ hxy t)
  rw [integral_const_mul] at Hm
  linarith only [hJ,Hm]

/-- Symmetrized two half segments use positive Jacobian ≥2^-d in the
subsequent L² convex-domain estimate. -/
theorem smooth_cell_pair_segment_bound {d:ℕ} {F:(Fin d→ℝ)→ℝ} (hF:ContDiff ℝ 1 F)
    {δ:ℝ} (hδ:0≤δ) {x y:Fin d→ℝ}
    (hxy:actualRadius (y-x)≤δ):
    (F x-F y)^2≤
      δ^2*(∫ t in Ioc (0:ℝ) (1/2),plateGradientEnergy F (plateSegment x y t))+
      δ^2*(∫ t in Ioc (0:ℝ) (1/2),plateGradientEnergy F (plateSegment y x t)):=by
  have hmid:plateSegment y x (1/2)=plateSegment x y (1/2):=by
    funext j
    simp [plateSegment]
    ring
  have H:=smooth_cell_half_segment_bound hF hδ hxy
  have hxy':actualRadius (x-y)≤δ:=by
    rw [←neg_sub y x,actual_radius_neg];exact hxy
  have H':=smooth_cell_half_segment_bound hF hδ hxy'
  rw [hmid] at H'
  nlinarith only [H,H',sq_nonneg (F x+F y-2*F (plateSegment x y (1/2)))]

#print axioms smooth_cell_pair_segment_bound
end
end ChasmanFreePlate
