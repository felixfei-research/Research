import LiebActualMinimumJetStrong

/-! The literal positive-slack residual value converges strongly
for arbitrary strong input roots. Dividing b by s only on positive
s converts the true nonlinear value into a bounded multiplier. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)

theorem actual_slack_B_joint_value_strong_ae (r s : ℕ→ActualPhysicalRootApprox d)
    (r0 s0 : ActualPhysicalRootApprox d) (δ : ℕ→ℝ) (δ0 : ℝ)
    (hr : ∀ n x,0≤(r n).f x) (hs : ∀ n x,0≤(s n).f x)
    (hr0 : ∀ x,0≤r0.f x) (hs0 : ∀ x,0≤s0.f x)
    (hδ : Tendsto δ atTop (𝓝 δ0)) (hδb : ∀ n,0≤δ n ∧ δ n≤1)
    (hδ0 : 0≤δ0 ∧ δ0≤1)
    (hPoint : ∀ᵐ x ∂volume,Tendsto (fun n=>(r n).f x) atTop (𝓝 (r0.f x)) ∧
      Tendsto (fun n=>(s n).f x) atTop (𝓝 (s0.f x)))
    (hS : Tendsto (fun n=>∫ x,((s n).f x-s0.f x)^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(slackB (δ n) ((r n).f x) ((s n).f x)-slackB δ0 (r0.f x) (s0.f x))^2) atTop (𝓝 0) := by
  let B n x := slackB (δ n) ((r n).f x) ((s n).f x)/(s n).f x
  let B0 x := slackB δ0 (r0.f x) (s0.f x)/s0.f x
  have hB n x : 0≤B n x ∧ B n x≤1 := by
    refine ⟨div_nonneg (Real.sqrt_nonneg _) (hs n x),?_⟩
    by_cases hz : (s n).f x=0
    · simp [B,hz]
    · apply (div_le_iff₀ (lt_of_le_of_ne (hs n x) (Ne.symm hz))).mpr
      simpa only [one_mul] using (actual_slack_partition_bounds (δ n) ((r n).f x) ((s n).f x)
        (hδb n).1 (hδb n).2 (hr n x) (hs n x)).2.2.2.2.2.2.2.1
  have hB0 x : 0≤B0 x ∧ B0 x≤1 := by
    refine ⟨div_nonneg (Real.sqrt_nonneg _) (hs0 x),?_⟩
    by_cases hz : s0.f x=0
    · simp [B0,hz]
    · apply (div_le_iff₀ (lt_of_le_of_ne (hs0 x) (Ne.symm hz))).mpr
      simpa only [one_mul] using (actual_slack_partition_bounds δ0 (r0.f x) (s0.f x)
        hδ0.1 hδ0.2 (hr0 x) (hs0 x)).2.2.2.2.2.2.2.1
  have hBM n : Measurable (B n) := (actual_slack_b_measurable (δ n) (r n).f (s n).f (r n).fMeasure (s n).fMeasure).div (s n).fMeasure
  have hB0M : Measurable B0 := (actual_slack_b_measurable δ0 r0.f s0.f r0.fMeasure s0.fMeasure).div s0.fMeasure
  have hP : ∀ᵐ x ∂volume,s0.f x=0 ∨ Tendsto (fun n=>B n x) atTop (𝓝 (B0 x)) := by
    filter_upwards [hPoint] with x hx
    by_cases h : s0.f x=0
    · exact Or.inl h
    · right
      have hc : Tendsto (fun n=>slackC (δ n)) atTop (𝓝 (slackC δ0)) := by
        unfold slackC
        exact (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x:=(1:ℝ))).sub (hδ.pow 2))
      have hb : Tendsto (fun n=>slackB (δ n) ((r n).f x) ((s n).f x)) atTop (𝓝 (slackB δ0 (r0.f x) (s0.f x))) := by
        unfold slackB
        exact (Real.continuous_sqrt.tendsto _).comp ((hx.2.pow 2).sub ((hc.pow 2).mul ((hx.1.min hx.2).pow 2)))
      exact hb.div hx.2 h
  have ht := actual_variable_bounded_product_L2_limit volume B B0 hB0 hB0M.aestronglyMeasurable
    s0.f (fun n=>(s n).f) hB (fun n=>(hBM n).aestronglyMeasurable)
    s0.fMem.aestronglyMeasurable (fun n=>(s n).fMem.aestronglyMeasurable)
    ((memLp_two_iff_integrable_sq_norm s0.fMem.aestronglyMeasurable).mp s0.fMem)
    (fun n=>(memLp_two_iff_integrable_sq_norm (s n).fMem.aestronglyMeasurable).mp (s n).fMem)
    (fun n=>(memLp_two_iff_integrable_sq_norm ((s n).fMem.sub s0.fMem).aestronglyMeasurable).mp ((s n).fMem.sub s0.fMem))
    (by simpa only [Real.norm_eq_abs,sq_abs] using hS) hP
  have hId (R T : ActualPhysicalRootApprox d) (c : ℝ) (hc : 0≤c ∧ c≤1) (hR : ∀ x,0≤R.f x) (hT : ∀ x,0≤T.f x) (x:E) :
      slackB c (R.f x) (T.f x)/T.f x*T.f x=slackB c (R.f x) (T.f x) := by
    by_cases hz : T.f x=0
    · simp [hz,slackB,min_eq_right (by simpa [hz] using hR x)]
    · exact div_mul_cancel₀ _ hz
  simpa only [Real.norm_eq_abs,sq_abs,smul_eq_mul,B,B0,hId _ _ _ (hδb _) (hr _) (hs _),hId _ _ _ hδ0 hr0 hs0] using ht

#print axioms actual_slack_B_joint_value_strong_ae
end LiebFiniteSpinSewing
