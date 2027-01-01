import RobinCapsuleFullSliceIntegrable
import RobinCapsuleSliceEstimates
import RobinCapsuleProfileSeam
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2400000
theorem cap_height_pos {d:ℕ} {y:CrossSection d} (hy:y∈ball 0 1):0<halfHeight y:=by
  have H:‖y‖<1:=by simpa [mem_ball,dist_zero_right] using hy
  unfold halfHeight
  exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg y])
theorem cap_full_mass_bound (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    let a:=D/2-ε
    let G:=f∘capCrossPull d ε
    capNormMass d D ε f≤(∫ p,G p^2 ∂capStripMeasure d a)+
      2*ε*(∫ y in ball (0:CrossSection d) 1,G (-a,y)^2+G (a,y)^2)+2*ε^2*capNormGrad d D ε f := by
  dsimp only
  let a:=D/2-ε
  let G:=f∘capCrossPull d ε
  let H:=fun z:Ambient d=>(bulkPartial 0 f z)^2
  have ha:0<a:=by dsimp [a];linarith
  have hG:Continuous G:=hf.continuous.comp (cap_cross_pull_continuous d ε)
  have hH:Continuous H:=(partial_continuous hf 0).pow 2
  have hI:=cap_strip_integrable d a (hG.pow 2)
  have hJ:IntegrableOn (fun y:CrossSection d=>G (-a,y)^2+G (a,y)^2) (ball 0 1) volume:=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0:CrossSection d) 1)
      (((hG.comp (continuous_const.prodMk continuous_id)).pow 2).add ((hG.comp (continuous_const.prodMk continuous_id)).pow 2)).continuousOn).mono_set ball_subset_closedBall
  have hK:=cap_full_slice_integrable d hε hD (hf.continuous.pow 2)
  have hL:=cap_full_slice_integrable d hε hD hH
  have E:capNormMass d D ε f=∫ y in ball (0:CrossSection d) 1,capFullSlice d D ε (fun z=>f z^2) y:=cap_full_slice_readout d hε hD (hf.continuous.pow 2)
  change capNormMass d D ε f≤(∫ p,G p^2 ∂capStripMeasure d a)+2*ε*(∫ y in ball (0:CrossSection d) 1,G (-a,y)^2+G (a,y)^2)+_
  rw [E]
  have hS:(∫ y in ball (0:CrossSection d) 1,capFullSlice d D ε (fun z=>f z^2) y)≤
      (∫ p,G p^2 ∂capStripMeasure d a)+2*ε*(∫ y in ball (0:CrossSection d) 1,G (-a,y)^2+G (a,y)^2)+
      2*ε^2*(∫ y in ball (0:CrossSection d) 1,capFullSlice d D ε H y) := by
    unfold capStripMeasure
    rw [integral_prod_symm _ hI,←integral_const_mul,←integral_const_mul,
      ←integral_add hI.integral_prod_right (hJ.const_mul _)]
    have hIJ:IntegrableOn (fun y:CrossSection d=>(∫ x in Ioo (-a) a,G (x,y)^2)+2*ε*(G (-a,y)^2+G (a,y)^2)) (ball 0 1) volume:=hI.integral_prod_right.add (hJ.const_mul _)
    rw [←integral_add hIJ (hL.const_mul _)]
    apply integral_mono_ae hK ((hI.integral_prod_right.add (hJ.const_mul _)).add (hL.const_mul _))
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hr:=mul_pos hε (cap_height_pos hy)
    have he:=mul_le_of_le_one_right hε.le (height_le_one y)
    have hg:ContDiff ℝ 1 (fun x=>G (x,y)):=hf.comp ((cap_axial_chart_smooth (ε•y)).of_le (by simp))
    have H1:=cap_full_slice_mass_bound ha hr he hg
    have E1 (x:ℝ):deriv (fun t=>G (t,y)) x=bulkPartial 0 f (capCrossPull d ε (x,y)):=cap_axial_chart_deriv (ε•y) hf x
    simp_rw [E1] at H1
    exact H1
  exact hS.trans (add_le_add_left (mul_le_mul_of_nonneg_left (cap_full_axial_le_grad d hε hD hf) (by positivity)) _)
theorem cap_full_end_diff_bound (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    let a:=D/2-ε
    let G:=f∘capCrossPull d ε
    (∫ y in ball (0:CrossSection d) 1,(G (-(a+ε*halfHeight y),y)-G (-a,y))^2+(G (a+ε*halfHeight y,y)-G (a,y))^2)≤ε*capNormGrad d D ε f := by
  dsimp only
  let a:=D/2-ε
  let G:=f∘capCrossPull d ε
  let H:=fun z:Ambient d=>(bulkPartial 0 f z)^2
  have ha:0<a:=by dsimp [a];linarith
  have hG:Continuous G:=hf.continuous.comp (cap_cross_pull_continuous d ε)
  have hH:Continuous H:=(partial_continuous hf 0).pow 2
  have hT:Continuous (halfHeight:CrossSection d→ℝ):=by unfold halfHeight;fun_prop
  have hJ:Continuous (fun y:CrossSection d=>(G (-(a+ε*halfHeight y),y)-G (-a,y))^2+(G (a+ε*halfHeight y,y)-G (a,y))^2):=by
    apply Continuous.add
    · exact ((hG.comp ((continuous_const.add (continuous_const.mul hT)).neg.prodMk continuous_id)).sub (hG.comp (continuous_const.prodMk continuous_id))).pow 2
    · exact ((hG.comp ((continuous_const.add (continuous_const.mul hT)).prodMk continuous_id)).sub (hG.comp (continuous_const.prodMk continuous_id))).pow 2
  have hI:= (ContinuousOn.integrableOn_compact (μ:=(volume:Measure (CrossSection d))) (isCompact_closedBall (0:CrossSection d) 1) hJ.continuousOn).mono_set ball_subset_closedBall
  have hL:=cap_full_slice_integrable d hε hD hH
  have hS:(∫ y in ball (0:CrossSection d) 1,(G (-(a+ε*halfHeight y),y)-G (-a,y))^2+(G (a+ε*halfHeight y,y)-G (a,y))^2)≤
      ε*(∫ y in ball (0:CrossSection d) 1,capFullSlice d D ε H y):=by
    rw [←integral_const_mul]
    apply integral_mono_ae hI (hL.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hr:=mul_pos hε (cap_height_pos hy)
    have he:=mul_le_of_le_one_right hε.le (height_le_one y)
    have hg:ContDiff ℝ 1 (fun x=>G (x,y)):=hf.comp ((cap_axial_chart_smooth (ε•y)).of_le (by simp))
    have H1:=cap_full_slice_end_diff ha hr he hg
    have E1 (x:ℝ):deriv (fun t=>G (t,y)) x=bulkPartial 0 f (capCrossPull d ε (x,y)):=cap_axial_chart_deriv (ε•y) hf x
    simp_rw [E1] at H1
    exact H1
  exact hS.trans (mul_le_mul_of_nonneg_left (cap_full_axial_le_grad d hε hD hf) hε.le)
#print axioms cap_height_pos
#print axioms cap_full_mass_bound
#print axioms cap_full_end_diff_bound
end RobinFull
