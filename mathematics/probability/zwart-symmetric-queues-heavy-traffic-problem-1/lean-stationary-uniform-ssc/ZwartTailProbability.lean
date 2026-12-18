import ZwartTailWeights
open Finset Set MeasureTheory Filter
open scoped BigOperators ENNReal
namespace ZwartStationary
variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

def capped (X : Trace I) (T : ℝ) (M : ℕ) : Prop :=
  ∀ t ∈ Icc 0 T, (X.active t).card ≤ M

def initialBad (X : Trace I) (K : ℝ) (m : ℝ) : Prop :=
  m < ((X.post K 0).card : ℝ)

def arrivalBad (X : Trace I) (K T m : ℝ) : Prop :=
  ∃ j ∈ X.eligible K T, m < ((X.pre K (X.birth j)).card : ℝ)

def layerBad (X : Trace I) (K T m : ℝ) : Prop :=
  ∃ t ∈ Icc 0 T, m + 1 < ((X.post K t).card : ℝ)

theorem layer_bad_subset (X : Trace I) {K T m : ℝ}
    (h : layerBad X K T m) : initialBad X K m ∨ arrivalBad X K T m := by
  obtain ⟨t, ht, hw⟩ := h
  rcases event_time_count X K t ht.1 with hp | ⟨i, hi, hp⟩
  · left
    have hp' : ((X.post K t).card : ℝ) ≤ (X.post K 0).card := by exact_mod_cast hp
    unfold initialBad
    linarith
  · right
    obtain ⟨hj, hp₀, hts, hm⟩ := mem_filter.mp hi
    refine ⟨i, mem_filter.mpr ⟨hj, hp₀, hts.trans ht.2, hm⟩, ?_⟩
    have hp' : ((X.post K t).card : ℝ) ≤ (X.pre K (X.birth i)).card + 1 := by
      exact_mod_cast hp
    linarith

theorem capped_layer_probability (μ : Measure Ω) (X : Ω → Trace I) (T : ℝ)
    (M : ℕ) (K m : ℝ) {p0 pp : ℝ≥0∞}
    (hin : μ {x | capped (X x) T M ∧ initialBad (X x) K m} ≤ p0)
    (harr : μ {x | capped (X x) T M ∧ arrivalBad (X x) K T m} ≤ pp) :
    μ {x | capped (X x) T M ∧ layerBad (X x) K T m} ≤ p0 + pp := by
  apply ((measure_mono ?_).trans (measure_union_le _ _)).trans (add_le_add hin harr)
  rintro x ⟨hc, h⟩
  exact (layer_bad_subset (X x) h).elim (fun hi => Or.inl ⟨hc, hi⟩) (fun ha => Or.inr ⟨hc, ha⟩)

theorem capped_bigMass_probability (μ : Measure Ω) (X : Ω → Trace I)
    {r b T B : ℝ} (M J : ℕ) (hr : 0 ≤ r) (hJ : ZwartDyadic.K r J ≤ b)
    (m : ℕ → ℝ) (p0 pp : ℕ → ℝ≥0∞)
    (hin : ∀ j ∈ range J, μ {x | capped (X x) T M ∧
      initialBad (X x) (ZwartDyadic.K r (j+1)) (m j)} ≤ p0 j)
    (harr : ∀ j ∈ range J, μ {x | capped (X x) T M ∧
      arrivalBad (X x) (ZwartDyadic.K r (j+1)) T (m j)} ≤ pp j)
    (hbudget : (∑ j ∈ range J, 2 * ZwartDyadic.K r (j+1) * (m j+1)) ≤ B) :
    μ {x | capped (X x) T M ∧ (∀ t ∈ Icc 0 T, ∀ i ∈ (X x).active t, (X x).residual i t ≤ r)
      ∧ ∃ t ∈ Icc 0 T, B < (X x).bigMass b t} ≤ ∑ j ∈ range J, (p0 j + pp j) := by
  let layer : ℕ → Set Ω := fun j =>
    {x | capped (X x) T M ∧ layerBad (X x) (ZwartDyadic.K r (j+1)) T (m j)}
  have hsub : {x | capped (X x) T M ∧
      (∀ t ∈ Icc 0 T, ∀ i ∈ (X x).active t, (X x).residual i t ≤ r) ∧
        ∃ t ∈ Icc 0 T, B < (X x).bigMass b t} ⊆ ⋃ j ∈ range J, layer j := by
    rintro x ⟨hc, hR, t, ht, hm⟩
    by_contra hg
    have hcount : ∀ j ∈ range J, (((X x).post (ZwartDyadic.K r (j+1)) t).card : ℝ) ≤ m j+1 := by
      intro j hj
      by_contra! h
      exact hg (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, hc, ⟨t, ht, h⟩⟩⟩)
    exact hm.not_ge (((tail_weights (X x) hr (hR t ht) J hJ).trans
      (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hcount j hj)
        (mul_nonneg (by norm_num) (ZwartDyadic.K_nonneg hr _)))).trans hbudget)
  exact (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    (sum_le_sum fun j hj => capped_layer_probability μ X T M _ _ (hin j hj) (harr j hj)))

end ZwartStationary
