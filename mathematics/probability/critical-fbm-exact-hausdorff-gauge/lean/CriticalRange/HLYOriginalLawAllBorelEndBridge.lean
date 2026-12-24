import CriticalRange.HLYOriginalCoverSynthesis
import CriticalRange.LiteralCriticalHausdorffOccupationFromHLY
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.Choose

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace CriticalRange
namespace HLYOriginalAllBorelBridge
noncomputable section

/-- A countable closed-ball cover can be zero-padded into the literal
natural-indexed diameter gauge without duplicating a positive-radius
ball or increasing the tsum. -/
private theorem literal_countable_cover_encode {d : ℕ}
    (K : Set (CriticalSpatial d)) (cap budget : ℝ≥0∞)
    {I : Type} [Countable I] (z : I → CriticalSpatial d) (r : I → ℝ)
    (hK : K ⊆ ⋃ i, closedBall (z i) (r i))
    (hr : ∀ i, 0 ≤ r i) (hCap : ∀ i, ENNReal.ofReal (2*r i) ≤ cap)
    (hCost : (∑' i, criticalDiameterGauge d (ENNReal.ofReal (2*r i))) ≤ budget) :
    ∃ (Z : ℕ → CriticalSpatial d) (R : ℕ → ℝ),
      (K ⊆ ⋃ j, closedBall (Z j) (R j)) ∧ (∀ j, 0 ≤ R j) ∧
      (∀ j, ENNReal.ofReal (2*R j) ≤ cap) ∧
      (∑' j, criticalDiameterGauge d (ENNReal.ofReal (2*R j))) ≤ budget := by
  classical
  letI : Encodable I := Encodable.ofCountable I
  let U : Set ℕ := range (Encodable.encode : I → ℕ)
  let e : I ≃ U := Encodable.equivRangeEncode I
  let Z (j : ℕ) : CriticalSpatial d := if h : j ∈ U then z (e.symm ⟨j,h⟩) else 0
  let R (j : ℕ) : ℝ := if h : j ∈ U then r (e.symm ⟨j,h⟩) else 0
  have hZ (i : I) : Z (e i).val = z i := by
    unfold Z
    rw [dif_pos (e i).property]
    exact congrArg z (e.symm_apply_apply i)
  have hR (i : I) : R (e i).val = r i := by
    unfold R
    rw [dif_pos (e i).property]
    exact congrArg r (e.symm_apply_apply i)
  refine ⟨Z,R,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hK hy)
    exact Set.mem_iUnion.2 ⟨(e i).val,by rwa [hZ,hR]⟩
  · intro j
    by_cases h : j ∈ U
    · simpa only [R,dif_pos h] using hr (e.symm ⟨j,h⟩)
    · simp [R,h]
  · intro j
    by_cases h : j ∈ U
    · simpa only [R,dif_pos h] using hCap (e.symm ⟨j,h⟩)
    · simp [R,h]
  · let f (j : ℕ) := criticalDiameterGauge d (ENNReal.ofReal (2*R j))
    have hSup : Function.support f ⊆ U := by
      intro j hj
      by_contra hj'
      have hf : f j = 0 := by simp [f,R,hj',criticalDiameterGauge_zero]
      exact hj hf
    calc
      _ = ∑' j : U, f j.val := (tsum_subtype_eq_of_support_subset hSup).symm
      _ = ∑' i : I, f (e i).val := (e.tsum_eq (fun j : U => f j.val)).symm
      _ = ∑' i : I, criticalDiameterGauge d (ENNReal.ofReal (2*r i)) := by
        apply tsum_congr
        intro i
        change criticalDiameterGauge d (ENNReal.ofReal (2 * R (e i).val)) =
          criticalDiameterGauge d (ENNReal.ofReal (2 * r i))
        rw [hR]
      _ ≤ _ := hCost

private theorem countable_rows_supply_native_HLY_ABI {d : ℕ}
    (K : Set (CriticalSpatial d)) (budget : ℝ≥0∞)
    (cap : ℕ → ℝ≥0∞) (hCap0 : Tendsto cap atTop (𝓝 0))
    (hRows : ∀ᶠ n : ℕ in atTop, ∃ (I : Type) (_ : Countable I)
      (z : I → CriticalSpatial d) (r : I → ℝ),
      (K ⊆ ⋃ i, closedBall (z i) (r i)) ∧
      (∀ i, 0 ≤ r i) ∧ (∀ i, ENNReal.ofReal (2*r i) ≤ cap n) ∧
      (∑' i, criticalDiameterGauge d (ENNReal.ofReal (2*r i))) ≤ budget) :
    HLYGammaZeroClosedBallCoverBudget K budget := by
  classical
  let Good (n : ℕ) := ∃ (z : ℕ → CriticalSpatial d) (r : ℕ → ℝ),
      (K ⊆ ⋃ i, closedBall (z i) (r i)) ∧
      (∀ i, 0 ≤ r i) ∧ (∀ i, ENNReal.ofReal (2*r i) ≤ cap n) ∧
      (∑' i, criticalDiameterGauge d (ENNReal.ofReal (2*r i))) ≤ budget
  have hGood : ∀ᶠ n in atTop, Good n := hRows.mono (fun n hn => by
    obtain ⟨I,hi,z,r,hK,hr,hcap,hCost⟩ := hn
    letI : Countable I := hi
    exact literal_countable_cover_encode K (cap n) budget z r hK hr hcap hCost)
  have hAll (n : ℕ) : ∃ (z : ℕ → CriticalSpatial d) (r : ℕ → ℝ), Good n →
      (K ⊆ ⋃ i, closedBall (z i) (r i)) ∧
      (∀ i, 0 ≤ r i) ∧ (∀ i, ENNReal.ofReal (2*r i) ≤ cap n) ∧
      (∑' i, criticalDiameterGauge d (ENNReal.ofReal (2*r i))) ≤ budget := by
    by_cases h : Good n
    · obtain ⟨z,r,hzr⟩ := h
      exact ⟨z,r,fun _ => hzr⟩
    · exact ⟨fun _ => 0,fun _ => 0,fun hn => (h hn).elim⟩
  choose z r hz using hAll
  exact ⟨cap,z,r,hCap0,hGood.mono (fun n hn => hz n hn)⟩


/-- Discharge the exact named HLY cover premise for the literal original
jointly measurable critical fBM, using its own open-aperture law. -/
theorem original_law_hly_cover_discharges_named_external_premise
    {N d : ℕ} {Ω : Type} [MeasurableSpace Ω] (hd : 0 < d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    {H : ℝ} (hH : 0 < H) (hH₁ : H < 1) (hDim : H*(d:ℝ)=(N:ℝ))
    (law : IsLiteralIsotropicFBMFiniteLaw P x H) :
    HLYGammaZeroExternalCoverBound P x (literalCriticalUnitCube N) := by
  have hNreal : (0 : ℝ) < (N:ℝ) := by
    rw [← hDim]
    exact mul_pos hH (Nat.cast_pos.mpr hd)
  have hN : 0 < N := Nat.cast_pos.mp hNreal
  obtain ⟨B,cap,hB,hCap,hRows⟩ :=
    HLYOriginalCoverSynthesis.original_hly_eventual_finite_budget_closed_ball_covers_from_original_law
      hN P x hx hH hH₁ hDim law hcx
  have hCube :
      HLYClosedWindowCharge.coordinateClosedBox N 0 1 = literalCriticalUnitCube N := by
    ext t
    change (∀ c : Fin N, (0 : ℝ) ≤ t c ∧ t c ≤ 1) ↔
      ∀ c : Fin N, t c ∈ Icc (0 : ℝ) 1
    rfl
  have hGauge (r : ℝ≥0∞) :
      HLYDeterministicGaugeCosts.criticalDiameterGauge d r = criticalDiameterGauge d r := rfl
  refine ⟨B,hB,?_⟩
  filter_upwards [hRows] with ω hω
  apply countable_rows_supply_native_HLY_ABI _ B cap hCap
  filter_upwards [hω] with n hn
  obtain ⟨I,hI,z,r,hCover,hr,hStageCap,hStageCost⟩ := hn
  refine ⟨I,hI,z,r,?_,hr,hStageCap,?_⟩
  · rw [← hCube]
    exact hCover
  · simpa only [hGauge] using hStageCost

/-- The represented original law and critical parameters give the
literal all-Borel occupation identity on one probability-one event.
The Hausdorff-completed measurability and image intersection are
the exact conclusions of the established conditional endpoint. -/
theorem literal_isotropic_critical_fbm_occupation_identity_from_original_cover
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0 < d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (hH : 0 < H) (hH₁ : H < 1) (hDim : H*(d:ℝ)=(N:ℝ))
    (law : IsLiteralIsotropicFBMFiniteLaw P x H) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ᵐ ω ∂P,
      ∀ (A : Set (ParameterEuclidean N)) (E : Set (CriticalSpatial d)),
        MeasurableSet A → MeasurableSet E →
        NullMeasurableSet (((fun t => x (ω,t)) '' A) ∩ E) (criticalDiameterMeasure d) ∧
        criticalDiameterMeasure d (((fun t => x (ω,t)) '' A) ∩ E) =
          c * (volume : Measure (ParameterEuclidean N)) (A ∩ (fun t => x (ω,t)) ⁻¹' E) := by
  exact literal_isotropic_critical_fbm_hausdorff_occupation_identity_of_hly
    hd P x hx hcx H hH hH₁ hDim law
    (original_law_hly_cover_discharges_named_external_premise hd P x hx hcx hH hH₁ hDim law)

end
end HLYOriginalAllBorelBridge
end CriticalRange

#print axioms CriticalRange.HLYOriginalAllBorelBridge.original_law_hly_cover_discharges_named_external_premise
#print axioms CriticalRange.HLYOriginalAllBorelBridge.literal_isotropic_critical_fbm_occupation_identity_from_original_cover
