import FBMBridgeControl
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Order.Compact

/-!
The pointwise conditional-survival calculation for the actual
endpoint-invisible direction. For any continuous residual observation with
a negative endpoint pair, a positive-measure set of values of an independent
standard Gaussian coefficient yields survival. This file does not establish
that an endpoint-conditioned residual decomposition exists.
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

theorem bridgeBump_nonneg (s t : ℝ) : 0 ≤ bridgeBump s t :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem bridgeBump_continuous (s : ℝ) : Continuous (bridgeBump s) := by
  unfold bridgeBump
  fun_prop

/-- Deterministic uniform threshold for the one Gaussian direction from
the exact bridge calculation. No assertion that the endpoint process
is a finite-dimensional nondegenerate diffusion is needed. -/
theorem bridge_survives_above {s : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : f 0 < 0) (hfs : f s < 0) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ≥ R, ∀ t ∈ Icc (0 : ℝ) s, f t - x*bridgeBump s t < 0 := by
  let K := Icc (0 : ℝ) s ∩ f ⁻¹' Ici 0
  have hc : IsCompact K := isCompact_Icc.inter_right (isClosed_Ici.preimage hf)
  have hpos (t : ℝ) (ht : t ∈ K) : 0 < bridgeBump s t := by
    have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 (by
      intro h; subst t; exact (not_le_of_gt hf0) ht.2)
    have hts : t < s := lt_of_le_of_ne ht.1.2 (by
      intro h; subst t; exact (not_le_of_gt hfs) ht.2)
    exact bridgeBump_pos s ⟨ht0,hts⟩
  have hd : ContinuousOn (fun t ↦ f t / bridgeBump s t) K :=
    hf.continuousOn.div (bridgeBump_continuous s).continuousOn (fun t ht ↦ (hpos t ht).ne')
  obtain ⟨M,hM⟩ := hc.bddAbove_image hd
  refine ⟨max 0 (M+1), le_max_left _ _, ?_⟩
  intro x hx t ht
  by_cases ht' : 0 ≤ f t
  · have hmem : t ∈ K := ⟨ht,ht'⟩
    have hbound : f t / bridgeBump s t ≤ M := hM ⟨t,hmem,rfl⟩
    have hr : M < x := lt_of_lt_of_le (lt_add_of_pos_right M zero_lt_one)
        ((le_max_right _ _).trans hx)
    exact sub_neg.mpr ((div_lt_iff₀ (hpos t hmem)).mp (hbound.trans_lt hr))
  · exact sub_neg.mpr ((lt_of_not_ge ht').trans_le
      (mul_nonneg ((le_max_left _ _).trans hx) (bridgeBump_nonneg s t)))

def bridgeSurvivalCoefficients (s a : ℝ) (f : ℝ → ℝ) : Set ℝ :=
  {x | ∀ t ∈ Icc (0 : ℝ) s, f t - (x/a)*bridgeBump s t ≤ 0}

theorem measurableSet_bridgeSurvivalCoefficients (s a : ℝ) (f : ℝ → ℝ) :
    MeasurableSet (bridgeSurvivalCoefficients s a f) := by
  have he : bridgeSurvivalCoefficients s a f =
      ⋂ t : Icc (0 : ℝ) s, {x | f (t : ℝ) - (x/a)*bridgeBump s (t : ℝ) ≤ 0} := by
    ext x
    simp only [bridgeSurvivalCoefficients, mem_setOf_eq, mem_iInter]
    constructor
    · intro h t
      exact h t t.2
    · intro h t ht
      exact h ⟨t,ht⟩
  rw [he]
  apply IsClosed.measurableSet
  apply isClosed_iInter
  intro t
  exact isClosed_le (by fun_prop) continuous_const

private theorem gaussianReal_Ioi_pos (z : ℝ) : 0 < gaussianReal 0 1 (Ioi z) := by
  apply pos_iff_ne_zero.mpr
  intro hz
  have hv := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) hz
  rw [Real.volume_Ioi] at hv
  exact ENNReal.top_ne_zero hv

theorem bridge_conditional_survival_positive {s a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Continuous f) (hf0 : f 0 < 0) (hfs : f s < 0) :
    0 < gaussianReal 0 1 (bridgeSurvivalCoefficients s a f) := by
  obtain ⟨R,hR,hshift⟩ := bridge_survives_above hf hf0 hfs
  refine (gaussianReal_Ioi_pos (R*a)).trans_le (measure_mono ?_)
  intro x hx t ht
  have hx' : R ≤ x/a := (le_div_iff₀ ha).mpr (le_of_lt hx)
  exact (hshift (x/a) hx' t ht).le

/-- The same normalized future coefficient works while preserving every
coordinate of the exact two-aggregate state at its initial and terminal
times. The residual path is still an input, not an assumed bridge law. -/
theorem endpoint_invisible_normal_survival (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    ∃ h : WhiteChannels, h ≠ 0 ∧
      (∀ i, ⟪latentVector H 0 i, h⟫_ℝ = 0 ∧ ⟪latentVector H s i, h⟫_ℝ = 0) ∧
      ∀ f : ℝ → ℝ, Continuous f → f 0 < 0 → f s < 0 →
        0 < gaussianReal 0 1 {x | ∀ t ∈ Icc (0 : ℝ) s,
          f t + (x/‖h‖)*⟪aggregateX H t,h⟫_ℝ ≤ 0} := by
  obtain ⟨h,hh,hend,hobs,_⟩ := endpoint_invisible_bridge_direction H hs
  refine ⟨h,hh,hend,fun f hf h0 h1 ↦ ?_⟩
  have he : {x | ∀ t ∈ Icc (0 : ℝ) s, f t + (x/‖h‖)*⟪aggregateX H t,h⟫_ℝ ≤ 0} =
      bridgeSurvivalCoefficients s ‖h‖ f := by
    ext x
    simp only [bridgeSurvivalCoefficients, mem_setOf_eq]
    constructor
    · intro hx t ht
      simpa only [hobs t ht, mul_neg, ← sub_eq_add_neg] using hx t ht
    · intro hx t ht
      simpa only [hobs t ht, mul_neg, ← sub_eq_add_neg] using hx t ht
  rw [he]
  exact bridge_conditional_survival_positive (norm_pos_iff.mpr hh) hf h0 h1

#print axioms bridge_survives_above
#print axioms endpoint_invisible_normal_survival

end PositiveHurstFBM
