import BrownianSpanDyadic
import BrownianSpanGaussian
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
open Set Filter Topology MeasureTheory ProbabilityTheory Finset ENNReal
open scoped ENNReal
namespace BrownianSpan
noncomputable def addBridge {Ω : Type*} (B : Ω→ℝ→ℝ) (x : Ω×ℝ) (t : ℝ) := B x.1 t + x.2*t

theorem near_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω→ℝ→ℝ) (hB : ∀ x, ContinuousOn (B x) timeUnit)
    (hU : ∀ h : Lag, Measurable (fun x => upperInc (B x) h))
    (hL : ∀ h : Lag, Measurable (fun x => lowerInc (B x) h))
    {a ω : ℝ} (ha : 0<a) (hω : 0≤ω) {n : ℕ} (i : CellIdx n) :
    let E := {x | i∈endpointCandidates (addBridge B x) a ω n}
    MeasurableSet E ∧ (μ.prod (gaussianReal 0 1)) E ≤
      ENNReal.ofReal ((8 * gaussianCeiling/a)*ω) := by
  classical
  have hgc : 0≤gaussianCeiling := by unfold gaussianCeiling; positivity
  have hE : {x | i∈endpointCandidates (addBridge B x) a ω n} =
      if a≤cellRight i then
        {x | |upperInc (B x.1) (endpoint i)+cellRight i*x.2|≤2*ω} ∪
        {x | |lowerInc (B x.1) (endpoint i)+cellRight i*x.2|≤2*ω}
      else (∅ : Set (Ω×ℝ)) := by
    ext x
    have hUpper := upperInc_affine_shift (hB x.1) (endpoint i) x.2
    have hLower := lowerInc_affine_shift (hB x.1) (endpoint i) x.2
    change upperInc (addBridge B x) (endpoint i) = _ at hUpper
    change lowerInc (addBridge B x) (endpoint i) = _ at hLower
    simp [endpointCandidates,hUpper,hLower,show (endpoint i : ℝ) = cellRight i from rfl,mul_comm]
  dsimp only
  rw [hE]
  split_ifs with hi
  · have hpos := ha.trans_le hi
    have hMu : MeasurableSet {x : Ω×ℝ | |upperInc (B x.1) (endpoint i)+cellRight i*x.2|≤2*ω} := by
      exact measurableSet_le ((((hU _).comp measurable_fst).add (measurable_snd.const_mul _)).abs) measurable_const
    have hMl : MeasurableSet {x : Ω×ℝ | |lowerInc (B x.1) (endpoint i)+cellRight i*x.2|≤2*ω} := by
      exact measurableSet_le ((((hL _).comp measurable_fst).add (measurable_snd.const_mul _)).abs) measurable_const
    refine ⟨hMu.union hMl,(measure_union_le _ _).trans ?_⟩
    refine (add_le_add (product_gaussian_extremum_anticons μ _ (hU _) hpos (by positivity))
      (product_gaussian_extremum_anticons μ _ (hL _) hpos (by positivity))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hdiv := div_le_div_of_nonneg_left (show 0≤2*(2*ω) by positivity) ha hi
    have hm := mul_le_mul_of_nonneg_right hdiv hgc
    calc
      _ ≤ ((2*(2*ω)/a)*gaussianCeiling)+((2*(2*ω)/a)*gaussianCeiling) :=
        add_le_add hm hm
      _ = _ := by ring
  · simp
end BrownianSpan
