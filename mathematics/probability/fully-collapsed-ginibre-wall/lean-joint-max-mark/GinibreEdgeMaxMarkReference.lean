import GinibreEdgeMaxMarkFubini
import Mathlib.Probability.ProductMeasure

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 3200000

def edgeExpMeasure (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (fun u => ENNReal.ofReal (2*a*Real.exp (-2*a*u)))

lemma edgeExpMeasure_prob (a : ℝ) (ha : 0 < a) : IsProbabilityMeasure (edgeExpMeasure a) := by
  constructor
  unfold edgeExpMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Ioi (a := -2*a) (by linarith) 0).const_mul _)
      (Eventually.of_forall (by intro; positivity)),integral_const_mul,
    integral_exp_mul_Ioi (a := -2*a) (by linarith) 0]
  rw [mul_zero,Real.exp_zero]
  have h : 2*a*(-1/(-2*a)) = 1 := by field_simp
  rw [h,ENNReal.ofReal_one]

lemma edgeExpMeasure_cdf (a q : ℝ) (ha : 0 < a) (hq : 0 ≤ q) :
    (edgeExpMeasure a).real (Iic q) = 1-Real.exp (-2*a*q) := by
  unfold edgeExpMeasure Measure.real
  rw [withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  have hs : Iic q ∩ Ioi (0:ℝ) = Ioc 0 q := by ext; simp [and_comm]
  rw [hs]
  have hI : IntegrableOn (fun u : ℝ => 2*a*Real.exp (-2*a*u)) (Ioc 0 q) := by
    have h : IntegrableOn (fun u : ℝ => 2*a*Real.exp (-2*a*u)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -2*a) (by linarith) 0).const_mul _
    exact h.mono_set (fun _ h => h.1)
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (by intro; positivity)),
    ENNReal.toReal_ofReal (integral_nonneg (by intro; positivity))]
  have h := edge_normal_mark_box_mass a q ha hq
  rw [integral_complex_ofReal] at h
  have ht := Complex.ofReal_injective h
  rwa [Measure.restrict_congr_set (Ioc_ae_eq_Icc.symm : (Icc (0:ℝ) q : Set ℝ) =ᵐ[volume] Ioc 0 q)] at ht

def edgeExpMarks (a : ℝ) (ha : 0 < a) : Measure (ℕ → ℝ) :=
  @Measure.infinitePi ℕ (fun _ => ℝ) _ (fun _ => edgeExpMeasure a) (fun _ => edgeExpMeasure_prob a ha)

lemma edgeExpMarks_prob (a : ℝ) (ha : 0 < a) : IsProbabilityMeasure (edgeExpMarks a ha) := by
  letI : IsProbabilityMeasure (edgeExpMeasure a) := edgeExpMeasure_prob a ha
  unfold edgeExpMarks
  infer_instance

lemma edgeExpMarks_apply_coords (a : ℝ) (ha : 0 < a) (J : Finset ℕ) (T : ℕ → Set ℝ)
    (hT : ∀ i ∈ J, MeasurableSet (T i)) :
    edgeExpMarks a ha {z | ∀ i ∈ J, z i ∈ T i} = ∏ i ∈ J, edgeExpMeasure a (T i) := by
  letI : IsProbabilityMeasure (edgeExpMeasure a) := edgeExpMeasure_prob a ha
  unfold edgeExpMarks
  change Measure.infinitePi (fun _ : ℕ => edgeExpMeasure a) ((J : Set ℕ).pi T) = _
  exact Measure.infinitePi_pi _ hT

lemma edgeExpMarks_apply_one (a : ℝ) (ha : 0 < a) (i : ℕ) (T : Set ℝ) (hT : MeasurableSet T) :
    edgeExpMarks a ha {z | z i ∈ T} = edgeExpMeasure a T := by
  letI : IsProbabilityMeasure (edgeExpMeasure a) := edgeExpMeasure_prob a ha
  have h := (measurePreserving_eval_infinitePi (μ := fun _ : ℕ => edgeExpMeasure a) i).measure_preimage hT.nullMeasurableSet
  exact h

lemma edgeExpMarks_nonneg (a : ℝ) (ha : 0 < a) :
    ∀ᵐ u ∂edgeExpMarks a ha, ∀ i : ℕ, 0 ≤ u i := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  simp only [not_le]
  change edgeExpMarks a ha {z | z i ∈ Iio 0} = 0
  rw [edgeExpMarks_apply_one a ha i _ measurableSet_Iio]
  unfold edgeExpMeasure
  rw [withDensity_apply _ measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    show Iio (0:ℝ) ∩ Ioi 0 = ∅ by
      ext x
      change (x < 0 ∧ 0 < x) ↔ False
      exact ⟨fun h => lt_asymm h.1 h.2,False.elim⟩,
    Measure.restrict_empty,lintegral_zero_measure]

/-- Classical unmarked Airy strip data, as a finite enumeration above any
fixed lower threshold. Its bounded-window generating law handles arbitrary
bounded measurable unmarked tests. No marked or Ginibre convergence is input. -/
structure EdgeUnmarkedAiryStripData {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (K : ℝ → ℝ → ℂ) (F₂ : ℝ → ℝ) where
  count : ℝ → Ω → ℕ
  height : ℝ → ℕ → Ω → ℝ
  count_measurable : ∀ s, Measurable (count s)
  height_measurable : ∀ s i, Measurable (height s i)
  height_lower : ∀ s, ∀ᵐ x ∂ν, ∀ i < count s x, s < height s i x
  height_distinct : ∀ s, ∀ᵐ x ∂ν, ∀ i < count s x, ∀ j < count s x,
    height s i x = height s j x → i = j
  bounded_weighted : ∀ s V (w : ℝ → ℂ), Measurable w → (∀ v, ‖w v‖ ≤ 1) →
    (∀ v ∉ Icc s V, w v = 0) →
    (∫ x, ∏ i ∈ Finset.range (count s x), (1+w (height s i x)) ∂ν) =
      edgeUnmarkedWeightedFredholm (volume.restrict (Icc s V)) K w
  left_CDF : Tendsto F₂ atBot (𝓝 0)
  max_CDF : ∀ s t, s ≤ t →
    ν.real {x | ∀ i < count s x, height s i x ≤ t} = F₂ (Real.sqrt 2*t)
  no_points_CDF : ∀ s,
    ν.real {x | count s x = 0} = F₂ (Real.sqrt 2*s)

def edgeAiryMarksPoints {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {K : ℝ → ℝ → ℂ}
    {F₂ : ℝ → ℝ} (D : EdgeUnmarkedAiryStripData ν K F₂) (s : ℝ)
    (z : Ω × (ℕ → ℝ)) : Set (ℝ × ℝ) :=
  {p | ∃ i < D.count s z.1, p = (z.2 i,D.height s i z.1)}

lemma edgeAiryMarksPoints_measurable_nohit {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {K : ℝ → ℝ → ℂ} {F₂ : ℝ → ℝ} (D : EdgeUnmarkedAiryStripData ν K F₂) (s : ℝ)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    MeasurableSet {z : Ω × (ℕ → ℝ) | Disjoint (edgeAiryMarksPoints D s z) S} := by
  have h : {z : Ω × (ℕ → ℝ) | Disjoint (edgeAiryMarksPoints D s z) S} =
      ⋂ i : ℕ, {z : Ω × (ℕ → ℝ) | ¬ i < D.count s z.1 ∨ (z.2 i,D.height s i z.1) ∉ S} := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_iInter,edgeAiryMarksPoints,Set.disjoint_left]
    constructor
    · intro h i
      by_cases hi : i < D.count s z.1
      · exact Or.inr (fun hiS => h ⟨i,hi,rfl⟩ hiS)
      · exact Or.inl hi
    · rintro h p ⟨i,hi,rfl⟩ hp
      exact (h i).elim (fun hn => hn hi) (fun hn => hn hp)
  rw [h]
  exact MeasurableSet.iInter (fun i =>
    (measurableSet_lt measurable_const ((D.count_measurable s).comp measurable_fst)).compl.union
      ((((measurable_pi_apply i).comp measurable_snd).prodMk
        ((D.height_measurable s i).comp measurable_fst)) hS).compl)

#print axioms edgeExpMarks_apply_coords
#print axioms edgeAiryMarksPoints_measurable_nohit
end
end GinibreWall
