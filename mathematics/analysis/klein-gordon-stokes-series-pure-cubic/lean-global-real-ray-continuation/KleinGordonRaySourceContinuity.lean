import KleinGordonRayHistoryContinuity
import Mathlib.Analysis.Normed.Group.FunctionSeries

open scoped ENNReal NNReal
open MeasureTheory Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem rayNonlinear_causal (c : ℕ→ℂ) (g : ℝ→Wiener) (hgc : Causal g) : Causal (rayNonlinear c g) := by
  intro t ht
  unfold rayNonlinear
  simp only [rayFold_causal g hgc _ t ht,smul_zero,tsum_zero]

theorem rayDerivativeKernel_causal (c : ℕ→ℂ) (g : ℝ→Wiener) (hgc : Causal g) : Causal (rayDerivativeKernel c g) := by
  intro t ht
  unfold rayDerivativeKernel
  simp only [rayFold_causal g hgc _ t ht,smul_zero,tsum_zero]

/-- The full actual nonlinear forcing is continuous for the cutoff history,
including both endpoints. Absolute uniform convergence is derived from the
factorial fold estimate, rather than assumed. -/
theorem actual_rayNonlinear_continuous (g : ℝ→Wiener) (hg : BoundedIntegrable g)
    (hgc : Causal g) (a : ℝ) (hreg : ∀ x, x≠0→x≠a→ContinuousAt g x)
    (c : ℕ→ℂ) (Q : ℝ) (hQ : 1≤Q) (hc : ∀ n,‖c n‖≤Q^(n+1)) :
    Continuous (rayNonlinear c g) := by
  obtain ⟨hi,B,hB,hb⟩ := hg
  apply continuous_iff_continuousAt.2
  intro x
  let L := max Q (max B (|x|+1))
  have hL : 1≤L := hQ.trans (le_max_left _ _)
  have hBL : B≤L := (le_max_left _ _).trans (le_max_right _ _)
  have hQL : Q≤L := le_max_left _ _
  have hxL : |x|+1≤L := (le_max_right _ _).trans (le_max_right _ _)
  have hcoef : ∀ n,‖c n‖≤L^(n+1) := fun n=>(hc n).trans (pow_le_pow_left₀ (by linarith) hQL _)
  have hcont : ContinuousOn (rayNonlinear c g) (Icc (-L) L) := by
    unfold rayNonlinear
    apply continuousOn_tsum
      (fun n => (continuous_const.smul (rayFold_continuous_of_two_cutoffs g ⟨hi,B,hB,hb⟩ a hreg (n+1))).continuousOn)
      (rayEnvelope_summable L)
    intro n t ht
    by_cases hz : t<0
    · rw [rayFold_causal g hgc _ t hz,smul_zero,norm_zero]
      exact rayEnvelope_nonnegative L hL n
    · exact rayNonlinear_term_bound g ⟨hi,B,hB,hb⟩ hgc c L hL
        (fun t _=>(hb t).trans hBL) hcoef t ⟨le_of_not_gt hz,ht.2⟩ n
  apply hcont.continuousAt
  refine mem_of_superset (isOpen_Ioo.mem_nhds (show x∈Ioo (-L) L from ?_)) Ioo_subset_Icc_self
  have h1 := le_abs_self x
  have h2 := neg_abs_le x
  exact ⟨by linarith,by linarith⟩

/-- The actual complete derivative-kernel series of the cutoff history is
globally continuous. In particular the preceding linear vanishing estimate
is now for the exact continuous convolution kernel. -/
theorem actual_rayKernel_continuous (g : ℝ→Wiener) (hg : BoundedIntegrable g)
    (hgc : Causal g) (a : ℝ) (hreg : ∀ x, x≠0→x≠a→ContinuousAt g x)
    (c : ℕ→ℂ) (Q : ℝ) (hQ : 1≤Q) (hc : ∀ n,‖c n‖≤Q^(n+1)) :
    Continuous (rayDerivativeKernel c g) := by
  obtain ⟨hi,B,hB,hb⟩ := hg
  apply continuous_iff_continuousAt.2
  intro x
  let L := max Q (max B (|x|+1))
  have hL : 1≤L := hQ.trans (le_max_left _ _)
  have hBL : B≤L := (le_max_left _ _).trans (le_max_right _ _)
  have hQL : Q≤L := le_max_left _ _
  have hxL : |x|+1≤L := (le_max_right _ _).trans (le_max_right _ _)
  have hcoef : ∀ n,‖c n‖≤L^(n+1) := fun n=>(hc n).trans (pow_le_pow_left₀ (by linarith) hQL _)
  have hcont : ContinuousOn (rayDerivativeKernel c g) (Icc (-L) L) := by
    unfold rayDerivativeKernel
    apply continuousOn_tsum
      (fun n => (continuous_const.smul (rayFold_continuous_of_two_cutoffs g ⟨hi,B,hB,hb⟩ a hreg n)).continuousOn)
      (rayEnvelope_summable L)
    intro n t ht
    by_cases hz : t<0
    · rw [rayFold_causal g hgc _ t hz,smul_zero,norm_zero]
      exact rayEnvelope_nonnegative L hL n
    · exact rayKernel_term_bound g ⟨hi,B,hB,hb⟩ hgc c L hL
        (fun t _=>(hb t).trans hBL) hcoef t ⟨le_of_not_gt hz,ht.2⟩ n
  apply hcont.continuousAt
  refine mem_of_superset (isOpen_Ioo.mem_nhds (show x∈Ioo (-L) L from ?_)) Ioo_subset_Icc_self
  have h1 := le_abs_self x
  have h2 := neg_abs_le x
  exact ⟨by linarith,by linarith⟩

end KGActual

#print axioms KGActual.actual_rayNonlinear_continuous
#print axioms KGActual.actual_rayKernel_continuous
