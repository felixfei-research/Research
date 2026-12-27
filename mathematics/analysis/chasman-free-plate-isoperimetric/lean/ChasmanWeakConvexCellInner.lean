import ChasmanConvexCellVariance
import ChasmanActualBallPoincare

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 6000000

/-- Variance Poincaré on every strictly inner ball for genuine weak
L² derivatives defined on the unit ball, with an explicit dimension
constant. This theorem has no smoothness or boundary trace assumption
on the input field. -/
theorem plate_weak_convex_cell_inner_variance {d:ℕ}(hd:2≤d)
    {R:ℝ}(hR:0<R)(hR1:R<1)
    {S:Set (Fin d→ℝ)} (hS:MeasurableSet S) (hConv:Convex ℝ S)
    (hSub:S⊆actualRadiusBall d R) {δ:ℝ} (hδ:0≤δ)
    (hdiam:∀ x∈S,∀ y∈S,actualRadius (y-x)≤δ)
    (F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀j,PlateWeakPartialOn (actualOriginBall d) j F (G j)):
    let μ:=volume.restrict S
    let V:=μ.real univ
    V*(∫x,F x^2 ∂μ)-(∫x,F x ∂μ)^2≤
      2*δ^2*(2:ℝ)^d*V*(∑j,∫x,(G j x)^2 ∂μ) := by
  let μ:Measure (Fin d→ℝ):=volume.restrict S
  let V:ℝ:=μ.real univ
  have hb:Bornology.IsBounded S:=(actual_radiusBall_bounded d R).subset hSub
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact hb.measure_lt_top⟩
  have hV:0≤V:=measureReal_nonneg
  have hm:μ≤volume.restrict (actualOriginBall d):=Measure.restrict_mono (hSub.trans (radiusBall_subset_origin hR1.le)) le_rfl
  have hFL:MemLp F 2 μ:=hF.mono_measure hm
  have hGL(j:Fin d):MemLp (G j) 2 μ:=(hG j).mono_measure hm
  intro μ' V'
  change V*(∫x,F x^2 ∂μ)-(∫x,F x ∂μ)^2≤2*δ^2*(2:ℝ)^d*V*(∑j,∫x,(G j x)^2 ∂μ)
  let C:ℝ:=2*δ^2*(2:ℝ)^d*V*(d:ℝ)+2*V
  have hC:0≤C:=by unfold C;positivity
  apply le_of_forall_pos_le_add
  intro e he
  let ε:=e/(C+1)
  have hε:0<ε:=div_pos he (by positivity)
  obtain ⟨f,hf,hErr,hErrG⟩:=plate_weak_ball_smooth_approximation hd hR hR1 hε F G hF hG hW
  have hmSub:μ≤volume.restrict (actualRadiusBall d R):=Measure.restrict_mono hSub le_rfl
  have hfL:MemLp f 2 μ:=(plate_memLp_continuous_radiusBall hf.continuous).mono_measure hmSub
  have hVapprox:=plate_variance_approx_bound F f hFL hfL
  have hVF: (∫x,(F x-f x)^2 ∂μ)≤ε:=by
    have hE: (∫x,(f x-F x)^2 ∂μ)≤ε:=
      (integral_mono_measure hmSub (Eventually.of_forall (fun x=>sq_nonneg _))
        (((plate_memLp_continuous_radiusBall hf.continuous).sub (hF.mono_measure (Measure.restrict_mono (radiusBall_subset_origin hR1.le) le_rfl))).integrable_sq)).trans hErr
    have E:(fun x=>(F x-f x)^2)=(fun x=>(f x-F x)^2):=by funext x;ring
    rw [E];exact hE
  have hsmooth:=smooth_convex_cell_variance_poincare hConv hS hb hδ hdiam f hf
  change V*(∫x,f x^2 ∂μ)-(∫x,f x ∂μ)^2≤
      (δ^2/2)*(2:ℝ)^d*V*(∫x,plateGradientEnergy f x ∂μ) at hsmooth
  have hPartial(j:Fin d):MemLp (platePartial f j) 2 μ:=
    (plate_memLp_continuous_radiusBall ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)).mono_measure hmSub
  have hGrad(j:Fin d):(∫x,(platePartial f j x)^2 ∂μ)≤
      2*(∫x,(G j x)^2 ∂μ)+2*ε:=by
    have HI:Integrable (fun x=>(platePartial f j x)^2) μ:=(hPartial j).integrable_sq
    have HG:Integrable (fun x=>(G j x)^2) μ:=(hGL j).integrable_sq
    have HE:Integrable (fun x=>(platePartial f j x-G j x)^2) μ:=((hPartial j).sub (hGL j)).integrable_sq
    have H:=integral_mono HI ((HG.const_mul 2).add (HE.const_mul 2))
      (fun x=>show (platePartial f j x)^2≤2*(G j x)^2+2*(platePartial f j x-G j x)^2 by
        nlinarith [sq_nonneg (G j x-(platePartial f j x-G j x))])
    simp only [Pi.add_apply] at H
    rw [integral_add (HG.const_mul 2) (HE.const_mul 2),integral_const_mul,integral_const_mul] at H
    have HE':(∫x,(platePartial f j x-G j x)^2 ∂μ)≤ε:=
      (integral_mono_measure hmSub (Eventually.of_forall (fun x=>sq_nonneg _))
        (((plate_memLp_continuous_radiusBall ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)).sub
          ((hG j).mono_measure (Measure.restrict_mono (radiusBall_subset_origin hR1.le) le_rfl))).integrable_sq)).trans (hErrG j)
    linarith only [H,HE']
  have Hsum:(∫x,plateGradientEnergy f x ∂μ)≤
      2*(∑j,∫x,(G j x)^2 ∂μ)+2*(d:ℝ)*ε:=by
    unfold plateGradientEnergy
    rw [integral_finset_sum _ (fun j _=>(hPartial j).integrable_sq)]
    calc
      _≤∑j,(2*(∫x,(G j x)^2 ∂μ)+2*ε):=Finset.sum_le_sum (fun j _=>hGrad j)
      _=_:=by rw [Finset.sum_add_distrib,←Finset.mul_sum];simp;ring
  change V*(∫x,F x^2 ∂μ)-(∫x,F x ∂μ)^2≤
    2*(V*(∫x,f x^2 ∂μ)-(∫x,f x ∂μ)^2)+2*V*(∫x,(F x-f x)^2 ∂μ) at hVapprox
  have HH:=mul_le_mul_of_nonneg_left Hsum (show 0≤(δ^2/2)*(2:ℝ)^d*V by positivity)
  have HE:=mul_le_mul_of_nonneg_left hVF (show 0≤2*V by positivity)
  have Hbound:V*(∫x,F x^2 ∂μ)-(∫x,F x ∂μ)^2≤
      2*δ^2*(2:ℝ)^d*V*(∑j,∫x,(G j x)^2 ∂μ)+C*ε:=by
    unfold C
    linarith only [hVapprox,hsmooth,HH,HE]
  have hCE:C*ε≤e:=by
    unfold ε
    rw [←mul_div_assoc,div_le_iff₀ (by positivity:0<C+1)]
    nlinarith only [he]
  linarith only [Hbound,hCE]

#print axioms plate_weak_convex_cell_inner_variance
end
end ChasmanFreePlate
