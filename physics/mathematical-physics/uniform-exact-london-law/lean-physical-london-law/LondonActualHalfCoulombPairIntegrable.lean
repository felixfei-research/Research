import LondonActualTwoElectronIonicGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 18000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- The literal pair electron-electron half Coulomb form is absolutely
integrable on every actual compact physical spatial wave, despite
the diagonal singularity. Uniform row domination comes from a
translated radius-2T Coulomb ball. -/
theorem actual_london_compact_pair_half_coulomb_integrable (hDim:Module.finrank ℝ E=3)
    (F:E×E→ℝ)(hF:Continuous F){T:ℝ}(hT:0≤T)
    (hL:∀x z:E,T≤‖x‖→F (x,z)=0)(hR:∀x z:E,T≤‖z‖→F (x,z)=0):
    Integrable (fun p:E×E=>(1/2:ℝ)*‖p.1-p.2‖⁻¹*(F p)^2) (μ.prod μ):=by
  let C:=closedBall (0:E) T
  let K:=C ×ˢ C
  have hK:IsCompact K:=(isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨B0,hB0⟩:=hK.exists_bound_of_continuousOn hF.continuousOn
  let B:=max 0 B0
  have hB:∀p:E×E, |F p|≤B:=by
    intro p
    by_cases hp:p∈K
    · exact (hB0 p hp).trans (le_max_right _ _)
    · have H:T<‖p.1‖ ∨ T<‖p.2‖:=by simpa only [K,C,mem_prod,mem_closedBall,dist_zero_right,not_and_or,not_le] using hp
      rcases H with H|H
      · rw [show F p=0 from hL p.1 p.2 H.le,abs_zero];exact le_max_left _ _
      · rw [show F p=0 from hR p.1 p.2 H.le,abs_zero];exact le_max_left _ _
  let V:=fun p:E×E=>(1/2:ℝ)*‖p.1-p.2‖⁻¹*(F p)^2
  have hVM:Measurable V:=by have hFM:=hF.measurable;unfold V;measurability
  let W:=(closedBall (0:E) (2*T)).indicator (fun x:E=>‖x‖⁻¹)
  have hWi:Integrable W μ:=by
    have H:=actual_london_coulomb_ball_integrable μ hDim (2*T)
    have hEq:londonCoulombKernel (0:E)=(fun x:E=>‖x‖⁻¹):=by funext x;simp [londonCoulombKernel]
    rw [hEq] at H
    exact H
  have hW0:∀x:E,0≤W x:=by
    intro x
    by_cases hx:x∈closedBall (0:E) (2*T) <;> simp [W,hx] <;> positivity
  let A:=C.indicator (fun _ : E=>(1:ℝ))
  have hAi:Integrable A μ:=(integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne (by simp))
  have hM:∀x z:E,‖V (x,z)‖≤(B^2/2)*A x*W (z-x):=by
    intro x z
    have hV0:0≤V (x,z):=by unfold V;positivity
    rw [Real.norm_eq_abs,abs_of_nonneg hV0]
    by_cases hx:x∈C
    · by_cases hz:z∈C
      · have hxN:‖x‖≤T:=by simpa [C,mem_closedBall,dist_zero_right] using hx
        have hzN:‖z‖≤T:=by simpa [C,mem_closedBall,dist_zero_right] using hz
        have hNorm:‖z-x‖≤2*T:=(norm_sub_le _ _).trans (by linarith)
        have hWx:z-x∈closedBall (0:E) (2*T):=by simpa [mem_closedBall,dist_zero_right] using hNorm
        have hF2:(F (x,z))^2≤B^2:=by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB (x,z)) 2
        unfold V A W
        rw [indicator_of_mem hx,indicator_of_mem hWx,mul_one,norm_sub_rev x z]
        have H:=mul_le_mul_of_nonneg_left hF2 (show 0≤(1/2:ℝ)*‖z-x‖⁻¹ by positivity)
        nlinarith only [H]
      · have hN:T≤‖z‖:=le_of_lt (by simpa [C,mem_closedBall,dist_zero_right] using hz)
        unfold V
        rw [hR x z hN,zero_pow (by norm_num:2≠0),mul_zero]
        exact mul_nonneg (mul_nonneg (by positivity) (by simp [A,hx])) (hW0 _)
    · have hN:T≤‖x‖:=le_of_lt (by simpa [C,mem_closedBall,dist_zero_right] using hx)
      unfold V A
      rw [hL x z hN,zero_pow (by norm_num:2≠0),mul_zero,indicator_of_notMem hx,mul_zero,zero_mul]
  have hRow(x:E):Integrable (fun z:E=>V (x,z)) μ:=by
    have hTr:Integrable (fun z:E=>W (z-x)) μ:=by
      have H:Integrable (fun z:E=>W (-x+z)) μ:=(measurePreserving_add_left μ (-x)).integrable_comp_of_integrable hWi
      simpa only [sub_eq_add_neg,add_comm] using H
    exact (hTr.const_mul ((B^2/2)*A x)).mono' (hVM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (Eventually.of_forall (hM x))
  have hOuter:Integrable (fun x:E=>∫z:E,‖V (x,z)‖ ∂μ) μ:=by
    apply (hAi.const_mul ((B^2/2)*(∫z:E,W z ∂μ))).mono' (hVM.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    filter_upwards [] with x
    have hPos:0≤∫z:E,‖V (x,z)‖ ∂μ:=integral_nonneg (fun _=>norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hPos]
    have hTr:Integrable (fun z:E=>W (z-x)) μ:=by
      have H:Integrable (fun z:E=>W (-x+z)) μ:=(measurePreserving_add_left μ (-x)).integrable_comp_of_integrable hWi
      simpa only [sub_eq_add_neg,add_comm] using H
    have H:=integral_mono (hRow x).norm (hTr.const_mul ((B^2/2)*A x)) (hM x)
    rw [integral_const_mul,show (∫z:E,W (z-x) ∂μ)=(∫z:E,W z ∂μ) by
      simpa only [sub_eq_add_neg,add_comm] using integral_add_left_eq_self (μ:=μ) W (-x)] at H
    exact H.trans_eq (by ring)
  exact (integrable_prod_iff hVM.aestronglyMeasurable).2 ⟨Eventually.of_forall hRow,hOuter⟩

theorem actual_london_two_electron_ionic_coulomb_gap_unconditional_core (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃ε:ℝ,0<ε ∧ ∀(ψ:E→E→ℝ),ContDiff ℝ 1 (fun p:E×E=>ψ p.1 p.2)→∀T:ℝ,0<T→
      (∀x z:E,T≤‖x‖→ψ x z=0)→(∀x z:E,T≤‖z‖→ψ x z=0)→
      ε*(∫p:E×E,(ψ p.1 p.2)^2 ∂μ.prod μ)≤
        londonPairAtomicForm μ b ψ+(∫p:E×E,(1/2:ℝ)*‖p.1-p.2‖⁻¹*(ψ p.1 p.2)^2 ∂μ.prod μ):=by
  obtain ⟨ε,hε,hG⟩:=actual_london_two_electron_ionic_coulomb_gap μ hDim b
  refine ⟨ε,hε,?_⟩
  intro ψ hψ T hT hL hR
  exact hG ψ hψ T hT hL hR (actual_london_compact_pair_half_coulomb_integrable μ hDim (fun p=>ψ p.1 p.2) hψ.continuous hT.le hL hR)

#print axioms actual_london_compact_pair_half_coulomb_integrable
#print axioms actual_london_two_electron_ionic_coulomb_gap_unconditional_core
end
end LondonLower
