import BrownianSpanDyadicProbability
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace BrownianSpan
variable {Ω : Type*} [MeasurableSpace Ω]
noncomputable def dyadCount (B : Ω→ℝ→ℝ) (a ω : ℝ) (n : ℕ) (x : Ω×ℝ) : ℝ≥0∞ :=
  (endpointCandidates (addBridge B x) a ω n).card

omit [MeasurableSpace Ω] in
theorem count_as_sum (B : Ω→ℝ→ℝ) (a ω : ℝ) (n : ℕ) (x : Ω×ℝ) :
    dyadCount B a ω n x = ∑ i : CellIdx n,
      ({y | i∈endpointCandidates (addBridge B y) a ω n} : Set (Ω×ℝ)).indicator (fun _ => (1:ℝ≥0∞)) x := by
  classical
  rw [dyadCount]
  calc
    _ = ∑ _ ∈ endpointCandidates (addBridge B x) a ω n, (1 : ℝ≥0∞) := by simp
    _ = _ := by
      simp only [Set.indicator_apply,Set.mem_setOf_eq]
      unfold endpointCandidates
      rw [Finset.sum_filter]
      simp

theorem dyad_count_moment (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω→ℝ→ℝ)
    (hB : ∀ x, ContinuousOn (B x) timeUnit)
    (hU : ∀ h : Lag, Measurable (fun x => upperInc (B x) h))
    (hL : ∀ h : Lag, Measurable (fun x => lowerInc (B x) h))
    {a ω : ℝ} (ha : 0<a) (hω : 0≤ω) (n : ℕ) :
    let ν := μ.prod (gaussianReal 0 1)
    Measurable (dyadCount B a ω n) ∧
      ∫⁻ x, dyadCount B a ω n x ∂ν ≤
        ENNReal.ofReal ((8*gaussianCeiling/a)* ((2:ℝ)^n*ω)) := by
  classical
  let ν := μ.prod (gaussianReal 0 1)
  let f (i : CellIdx n) : Ω×ℝ→ℝ≥0∞ :=
    ({y | i∈endpointCandidates (addBridge B y) a ω n} : Set (Ω×ℝ)).indicator (fun _ => 1)
  have hf (i) : Measurable (f i) := measurable_const.indicator (near_bound μ B hB hU hL ha hω i).1
  have hterm (i) : ∫⁻ x, f i x ∂ν ≤ ENNReal.ofReal ((8*gaussianCeiling/a)*ω) := by
    dsimp [f]
    rw [lintegral_indicator (near_bound μ B hB hU hL ha hω i).1]
    simpa [ν] using (near_bound μ B hB hU hL ha hω i).2
  change Measurable (dyadCount B a ω n) ∧ _
  have hcount : dyadCount B a ω n = fun x => ∑ i : CellIdx n,f i x := funext (count_as_sum B a ω n)
  rw [hcount]
  refine ⟨Finset.measurable_sum _ (fun i _ => hf i),?_⟩
  rw [lintegral_finset_sum _ (fun i _ => hf i)]
  calc
    _ ≤ ∑ _ : CellIdx n, ENNReal.ofReal ((8*gaussianCeiling/a)*ω) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by
      have hh : 0≤(8*gaussianCeiling/a)*ω := by unfold gaussianCeiling; positivity
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      push_cast
      congr 1
      ring
end BrownianSpan
