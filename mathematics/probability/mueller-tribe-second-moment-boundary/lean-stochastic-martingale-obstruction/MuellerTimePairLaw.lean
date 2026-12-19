import MuellerTensorLaplacian

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace MuellerMartingale
noncomputable section
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

theorem actual_pair_measure_jointly_measurable (μ : Measure Ω) [SFinite μ]
    (u : ℝ → Ω → Measure X)
    (hu : Measurable fun p : Ω × ℝ => (u p.2 p.1).prod (u p.2 p.1)) :
    Measurable fun s => physicalPairLaw μ (u s) := by
  -- A parameterized integral is measurable through the canonical kernel-product
  -- theorem only with a suitable s-finite kernel. For fixed μ the base kernel
  -- is finite, so this follows from measurable sections over constant μ.
  apply Measure.measurable_of_measurable_coe
  intro K hK
  have hh (s : ℝ) : physicalPairLaw μ (u s) K =
      ∫⁻ w,(u s w).prod (u s w) K ∂μ := by
    unfold physicalPairLaw
    exact Measure.bind_apply hK
      (hu.comp (measurable_id.prodMk measurable_const)).aemeasurable
  simp_rw [hh]
  exact ((Measure.measurable_coe hK).comp hu).lintegral_prod_left'

theorem actual_pair_time_rectangle_finite (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℝ) (hT : 0 ≤ T) (u : ℝ → Ω → Measure X) [∀ s w, SFinite (u s w)]
    (hu : Measurable fun p : Ω × ℝ => (u p.2 p.1).prod (u p.2 p.1))
    (K : Set X) (hK : MeasurableSet K) (A : ScalarTest μ T)
    (hCut : ∀ s ∈ Icc 0 T, ∀ᵐ w ∂μ, u s w K ≤ ENNReal.ofReal (A.obs w s)) :
    ((timeMeasure T).bind (fun s => physicalPairLaw μ (u s))) (K ×ˢ K) < ⊤ := by
  let m := timeMeasure T
  have hmeasure : Measurable fun s => physicalPairLaw μ (u s) :=
    actual_pair_measure_jointly_measurable μ u hu
  have hu' (s : ℝ) : Measurable fun w => (u s w).prod (u s w) :=
    hu.comp (measurable_id.prodMk measurable_const)
  let Q : Ω × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (A.obs p.1 p.2 ^ 2)
  have hQ : Measurable Q := (A.obsMeas.pow_const 2).ennreal_ofReal
  have iQ : (∫⁻ p,Q p ∂μ.prod m) < ⊤ := by
    exact lt_of_le_of_lt (lintegral_ofReal_le_lintegral_enorm _)
      (A.obs_sq_joint hT ⟨hT,le_rfl⟩).2
  rw [Measure.bind_apply (hK.prod hK) hmeasure.aemeasurable]
  calc
    _ ≤ ∫⁻ s, ∫⁻ w,Q (w,s) ∂μ ∂m := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with s hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1.le,hs.2⟩
      rw [physicalPairLaw_rectangle μ (u s) (hu' s) K K hK hK]
      apply lintegral_mono_ae
      filter_upwards [hCut s hs'] with w hw
      calc
        _ ≤ ENNReal.ofReal (A.obs w s)*ENNReal.ofReal (A.obs w s) := mul_le_mul' hw hw
        _ ≤ Q (w,s) := by
          unfold Q
          by_cases h : 0 ≤ A.obs w s
          · rw [← ENNReal.ofReal_mul h, pow_two]
          · simp [ENNReal.ofReal_eq_zero.2 (le_of_not_ge h)]
    _ = ∫⁻ p,Q p ∂μ.prod m := (lintegral_prod_symm Q hQ.aemeasurable).symm
    _ < ⊤ := iQ

theorem actual_pair_source_measure_measurable (μ : Measure Ω) [SFinite μ]
    (u : ℝ → Ω → Measure X)
    (hu : Measurable fun p : Ω × ℝ => (u p.2 p.1).prod (u p.2 p.1))
    (V : X × X → ℝ≥0∞) (hV : Measurable V) :
    Measurable fun s => (physicalPairLaw μ (u s)).withDensity V := by
  apply Measure.measurable_of_measurable_coe
  intro K hK
  simp_rw [withDensity_apply _ hK, ← lintegral_indicator hK]
  exact (Measure.measurable_lintegral (hV.indicator hK)).comp
    (actual_pair_measure_jointly_measurable μ u hu)

theorem actual_pair_time_source_finite
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ)
    (u : ℝ → Ω → Measure X)
    (hu : Measurable fun p : Ω × ℝ => (u p.2 p.1).prod (u p.2 p.1))
    (V q : X × X → ℝ≥0∞) (hV : Measurable V) (hq : Measurable q)
    (B : Ω → ℝ) (hB : Integrable B μ)
    (hSelf : ∀ᵐ w ∂μ, ENNReal.ofReal (B w) =
       ∫⁻ s, ∫⁻ z, V z * q z ∂(u s w).prod (u s w) ∂timeMeasure T)
    (K : Set (X × X)) (hK : MeasurableSet K) (hOne : ∀ z ∈ K, 1 ≤ q z) :
    ((timeMeasure T).bind (fun s => (physicalPairLaw μ (u s)).withDensity V)) K < ⊤ := by
  rw [Measure.bind_apply hK (actual_pair_source_measure_measurable μ u hu V hV).aemeasurable]
  exact (lintegral_mono fun s =>
    sourceMass_le_cutoffEnergy (physicalPairLaw μ (u s)) V K hK hV q hOne).trans_lt
      (bracket_energy_of_actual_self_bracket μ T u hu V q hV hq B hB hSelf)

#print axioms actual_pair_time_source_finite
#print axioms actual_pair_time_rectangle_finite
end
end MuellerMartingale
