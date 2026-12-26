import LondonActualCompactTestGradient

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

theorem actual_london_inverse_square_unit_translate (y:E):
    (∫x in closedBall y 1,(londonCoulombKernel y x)^2 ∂μ)=
      ∫x in closedBall (0:E) 1,(londonCoulombKernel 0 x)^2 ∂μ:=by
  rw [←integral_indicator measurableSet_closedBall,←integral_indicator measurableSet_closedBall]
  rw [←integral_add_left_eq_self y (μ:=μ) (f:=(closedBall y 1).indicator (fun x=>(londonCoulombKernel y x)^2))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hm:y+x∈closedBall y 1↔x∈closedBall (0:E) 1:=by
    simp [mem_closedBall,dist_eq_norm]
  have hk:londonCoulombKernel y (y+x)=londonCoulombKernel 0 x:=by
    unfold londonCoulombKernel
    rw [show y-(y+x)=-x by abel,show (0:E)-x=-x by abel]
  change (closedBall y 1).indicator (fun z=>(londonCoulombKernel y z)^2) (y+x)=
    (closedBall (0:E) 1).indicator (fun z=>(londonCoulombKernel 0 z)^2) x
  by_cases hx:x∈closedBall (0:E) 1
  · rw [indicator_of_mem (hm.mpr hx),indicator_of_mem hx,hk]
  · rw [indicator_of_notMem (fun h=>hx (hm.mp h)),indicator_of_notMem hx]

/-- True Fubini integrability of the direct Coulomb gradient paired
against bounded integrable continuous scalar charge and vector test.
The singularity is controlled by the actual local inverse-square
Haar integral from R12, uniform in the center. -/
theorem actual_london_newton_gradient_pair_integrable
    (hDim:Module.finrank ℝ E=3)(ρ:E→ℝ)(V:E→E)
    (hρ:Continuous ρ)(hV:Continuous V)(hρI:Integrable ρ μ)(hVI:Integrable V μ)
    {B:ℝ}(hB:0≤B)(hBd:∀x,‖V x‖≤B):
    Integrable (fun p:E×E=>ρ p.1 * inner ℝ (londonNewtonGradient p.2 p.1) (V p.2)) (μ.prod μ):=by
  let W:=fun p:E×E=>ρ p.1 * inner ℝ (londonNewtonGradient p.2 p.1) (V p.2)
  let D:=B*(∫x in closedBall (0:E) 1,(londonCoulombKernel 0 x)^2 ∂μ)+∫x,‖V x‖ ∂μ
  have hD:0≤D:=by
    unfold D
    exact add_nonneg (mul_nonneg hB (integral_nonneg (fun _=>sq_nonneg _))) (integral_nonneg (fun _=>norm_nonneg _))
  have hm:Measurable W:=by unfold W londonNewtonGradient londonCoulombKernel;fun_prop
  have H(y:E):=actual_london_inverse_square_weighted_bound μ hDim (fun x=>‖V x‖) hV.norm hVI.norm hB
    (fun x=>by simpa using hBd x) y
  have hK(x y:E):londonCoulombKernel x y=londonCoulombKernel y x:=by
    unfold londonCoulombKernel
    rw [norm_sub_rev]
  have hDom(y x:E):‖W (y,x)‖≤‖ρ y‖*((londonCoulombKernel y x)^2*‖V x‖):=by
    unfold W
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_inner_le_norm _ _).trans_eq (by rw [actual_london_newton_gradient_norm,hK x y])
  have hRow(y:E):Integrable (fun x=>W (y,x)) μ:=by
    have Hi:Integrable (fun x=>(londonCoulombKernel y x)^2*‖V x‖) μ:=
      (H y).1.congr (Eventually.of_forall (fun x=>by simp))
    apply (Hi.const_mul ‖ρ y‖).mono' (hm.comp measurable_prodMk_left).aestronglyMeasurable
    exact Eventually.of_forall (hDom y)
  have hIB(y:E):Integrable (fun x=>‖ρ y‖*((londonCoulombKernel y x)^2*‖V x‖)) μ:=
    ((H y).1.congr (Eventually.of_forall (fun x=>by simp))).const_mul _
  have hBound(y:E):(∫x,‖W (y,x)‖ ∂μ)≤‖ρ y‖*D:=by
    have H1:=integral_mono (hRow y).norm (hIB y) (hDom y)
    rw [integral_const_mul] at H1
    refine H1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have H2:=(H y).2
    simp only [Real.norm_eq_abs,abs_norm] at H2
    rwa [actual_london_inverse_square_unit_translate μ y] at H2
  have hRI:Integrable (fun y=>∫x,‖W (y,x)‖ ∂μ) μ:=by
    apply (hρI.norm.mul_const D).mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    exact Eventually.of_forall (fun y=>by rw [Real.norm_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))];exact hBound y)
  exact (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨Eventually.of_forall hRow,hRI⟩

/-- The single actual point-source divergence identity from the
classical normalized fundamental solution, for compact C¹ test. -/
def LondonPointKernelSecondWeak (c:ℝ):Prop:=
  ∀ (y:E)(U:E→ℝ)(V:E→E),Continuous U→Continuous V→
    (∀x,HasFDerivAt U (innerSL ℝ (V x)) x)→
    (∃r:ℝ,0<r ∧ ∀x,r≤‖x‖→U x=0)→
    (∫x,inner ℝ (londonNewtonGradient x y) (V x) ∂μ)=c*U y

/-- Obtain the full charge-field weak equation, rather than taking
it as a supplied many-center identity, from the two classical
point-kernel identities and actual Fubini. -/
theorem actual_london_charge_weak_newton_from_point_kernel
    (hDim:Module.finrank ℝ E=3)(ρ:E→ℝ)(gd:E→E)
    (hρ:Continuous ρ)(hρI:Integrable ρ μ){B:ℝ}(hB:0≤B)(hBd:∀x,‖ρ x‖≤B)
    (c:ℝ)(hFirst:LondonPointKernelFirstWeak μ ρ gd)
    (hSecond:LondonPointKernelSecondWeak (E:=E) μ c):
    LondonWeakNewton μ ρ (londonShiftedCoulomb μ gd) c:=by
  intro U V hU hV hD hSupp
  obtain ⟨r,hr,hs⟩:=hSupp
  obtain ⟨_,hVI,C,hC,hCd⟩:=actual_london_compact_test_gradient μ U V hV hD hr hs
  let W:=fun p:E×E=>ρ p.1*inner ℝ (londonNewtonGradient p.2 p.1) (V p.2)
  have hW:Integrable W (μ.prod μ):=actual_london_newton_gradient_pair_integrable μ hDim ρ V hρ hV hρI hVI hC hCd
  have hLeft(x:E):inner ℝ (londonShiftedCoulomb μ gd x) (V x)=∫y,W (y,x) ∂μ:=by
    rw [actual_london_direct_charge_field μ ρ gd hFirst x,real_inner_comm]
    have hI:=actual_london_newton_gradient_source_integrable μ hDim ρ hρ hρI hB hBd x
    rw [show inner ℝ (V x) (∫y,ρ y • londonNewtonGradient x y ∂μ)=
      (innerSL ℝ (V x)) (∫y,ρ y • londonNewtonGradient x y ∂μ) by rfl,
      ←ContinuousLinearMap.integral_comp_comm _ hI]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y=>by
      unfold W
      change inner ℝ (V x) (ρ y • londonNewtonGradient x y)=_
      rw [real_inner_smul_right,real_inner_comm])
  have hRight(y:E):(∫x,W (y,x) ∂μ)=ρ y*(c*U y):=by
    change (∫x,ρ y*inner ℝ (londonNewtonGradient x y) (V x) ∂μ)=_
    rw [integral_const_mul,hSecond y U V hU hV hD ⟨r,hr,hs⟩]
  simp_rw [hLeft]
  rw [←integral_integral_swap (f:=fun y x=>W (y,x)) hW]
  simp_rw [hRight]
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y=>by ring)

#print axioms actual_london_inverse_square_unit_translate
#print axioms actual_london_newton_gradient_pair_integrable
#print axioms actual_london_charge_weak_newton_from_point_kernel
end
end LondonLower
