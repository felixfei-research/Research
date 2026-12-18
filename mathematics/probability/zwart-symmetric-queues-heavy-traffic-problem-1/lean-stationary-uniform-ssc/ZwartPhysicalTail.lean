import ZwartTailArithmetic
import ZwartCampbell
open Finset Set MeasureTheory Filter
open scoped BigOperators ENNReal
namespace ZwartStationary
variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

theorem capped_initial_tail (μ : Measure Ω) (X : Ω → Trace I)
    (K T : ℝ) (M : ℕ) {p z : ℝ} (hT : 0 ≤ T) (hp : 0 ≤ p)
    (hcap0 : MeasurableSet {x | ((X x).active 0).card ≤ M})
    (hpost : Measurable fun x => (((X x).post K 0).card : ℝ))
    (hmgf : (∫⁻ x, ENNReal.ofReal (Real.exp (Real.log (3/2)*
          (((X x).post K 0).card : ℝ))) ∂μ.restrict {x | ((X x).active 0).card ≤ M}) ≤
      ENNReal.ofReal ((1+p/2)^M)) :
    μ {x | capped (X x) T M ∧ initialBad (X x) K (2*(M:ℝ)*p+z)} ≤
      ENNReal.ofReal (Real.exp (-(Real.log (3/2))*z)) := by
  have hsub : {x | capped (X x) T M ∧ initialBad (X x) K (2*(M:ℝ)*p+z)} ⊆
      {x | (2*(M:ℝ)*p+z) < (((X x).post K 0).card : ℝ)} ∩ {x | ((X x).active 0).card ≤ M} := by
    rintro x ⟨hc,hb⟩
    exact ⟨hb, hc 0 ⟨le_rfl,hT⟩⟩
  refine (measure_mono hsub).trans ?_
  rw [← Measure.restrict_apply' hcap0]
  exact stationary_capped_count_chernoff _ _ hpost M hp hmgf

end ZwartStationary

namespace ZwartStationary
open Finset Set MeasureTheory Filter
open scoped BigOperators ENNReal
variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

noncomputable def localFailure (μ : Measure Ω) (X : Ω → Trace I) (K m : ℝ) (M : ℕ) :=
  (μ.restrict {x | ((X x).active 0).card ≤ M}) {x | m < (((X x).post K 0).card : ℝ)}

theorem rare_threshold (μ : Measure Ω) (X : Ω → Trace I) (K T : ℝ) {u v : ℝ≥0∞}
    (h0 : μ {x | ((X x).post K 0).Nonempty} ≤ u)
    (h1 : μ {x | ((X x).eligible K T).Nonempty} ≤ v) :
    μ {x | ∃ t ∈ Icc 0 T, ((X x).post K t).Nonempty} ≤ u+v := by
  refine ((measure_mono ?_).trans (measure_union_le _ _)).trans (add_le_add h0 h1)
  rintro x ⟨t,ht,h⟩
  rcases initial_exceeds_or_mark (X x) ht.1 h with h₀ | h₁
  · exact Or.inl h₀
  · obtain ⟨i, hi⟩ := h₁
    obtain ⟨hij,hp,hb,hm⟩ := mem_filter.mp hi
    exact Or.inr ⟨i,mem_filter.mpr ⟨hij, hp, hb.trans ht.2, hm⟩⟩

theorem physical_dyadic_tail_bound (μ : Measure Ω) (X : Ω → Trace I)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable id ν)
    {T r b δ C : ℝ} (hT : 0 ≤ T) (hr : 0 < r) (hδ : 0 < δ) (hC : 0 ≤ C)
    (M L J : ℕ) (hJ : ZwartDyadic.K r J ≤ b)
    {pc pr pl : ℝ≥0∞}
    (hcap : μ {x | ¬ capped (X x) T M} ≤ pc)
    (hra : μ {x | ∃ t ∈ Icc 0 T, ((X x).post r t).Nonempty} ≤ pr)
    (hrl : μ {x | ∃ t ∈ Icc 0 T, ((X x).post (ZwartDyadic.K r L) t).Nonempty} ≤ pl)
    (hcap0 : MeasurableSet {x | ((X x).active 0).card ≤ M})
    (intensity : ℕ → ℝ)
    (hpos : ∀ j ∈ Finset.Ico L J, 0 ≤ intensity j)
    (hint : ∀ j ∈ Finset.Ico L J, intensity j ≤ C*4^j)
    (hpost : ∀ j ∈ Finset.Ico L J,
      Measurable fun x => (((X x).post (ZwartDyadic.K r (j+1)) 0).card : ℝ))
    (hmom : ∀ j ∈ Finset.Ico L J, (∫⁻ x, ENNReal.ofReal (Real.exp (Real.log (3/2)*
      (((X x).post (ZwartDyadic.K r (j+1)) 0).card : ℝ)))
        ∂μ.restrict {x | ((X x).active 0).card ≤ M}) ≤
      ENNReal.ofReal ((1+ν.real (Ioi (ZwartDyadic.K r (j+1)))/2)^M))
    (m : ℕ → ℝ := fun j => 2*(M:ℝ)*ν.real (Ioi (ZwartDyadic.K r (j+1))) + δ*(3/2)^j)
    (hm : ∀ j, m j = 2*(M:ℝ)*ν.real (Ioi (ZwartDyadic.K r (j+1))) + δ*(3/2)^j)
    (hcountM : ∀ j ∈ Finset.Ico L J,
      Measurable fun x => (markedViolations (X x) (ZwartDyadic.K r (j+1)) T (m j) M : ℝ≥0∞))
    (hcamp : ∀ j ∈ Finset.Ico L J,
      (∫⁻ x, (markedViolations (X x) (ZwartDyadic.K r (j+1)) T (m j) M : ℝ≥0∞) ∂μ) =
      ENNReal.ofReal (intensity j) * localFailure μ X (ZwartDyadic.K r (j+1)) (m j) M) :
    μ {x | ∃ t ∈ Icc 0 T,
      (8*(M:ℝ)*(∫ x in Ioi (ZwartDyadic.K r J), x ∂ν) + r*(4*δ+2*(1/2)^L))
        < (X x).bigMass b t} ≤ pc+pr+pl+
      ENNReal.ofReal ((1+C)*(24/(Real.log (3/2)*δ)^4)*(64/81)^L*(1-(64/81:ℝ))⁻¹) := by
  let k := ZwartDyadic.K r
  let localp (j : ℕ) := ν.real (Ioi (k (j+1)))
  let texp (j : ℕ) := Real.exp (-(Real.log (3/2))*(δ*(3/2)^j))
  let EC := {x | ¬ capped (X x) T M}
  let ER := {x | ∃ t ∈ Icc 0 T, ((X x).post r t).Nonempty}
  let EL := {x | ∃ t ∈ Icc 0 T, ((X x).post (k L) t).Nonempty}
  let EB (j : ℕ) := {x | capped (X x) T M ∧ layerBad (X x) (k (j+1)) T (m j)}
  let budget := 8*(M:ℝ)*(∫ x in Ioi (k J), x ∂ν) + r*(4*δ+2*(1/2)^L)
  have hlocal (j : ℕ) (hj : j ∈ Finset.Ico L J) :
      localFailure μ X (k (j+1)) (m j) M ≤ ENNReal.ofReal (texp j) := by
    unfold localFailure
    rw [hm]
    exact stationary_capped_count_chernoff _ _ (hpost j hj) M ENNReal.toReal_nonneg (hmom j hj)
  have hE (j : ℕ) (hj : j ∈ Finset.Ico L J) :
      μ (EB j) ≤ ENNReal.ofReal ((1+C*4^j)*texp j) := by
    have hi : μ {x | capped (X x) T M ∧ initialBad (X x) (k (j+1)) (m j)} ≤
        ENNReal.ofReal (texp j) := by
      rw [hm]
      exact capped_initial_tail μ X _ _ _ hT ENNReal.toReal_nonneg hcap0
        (hpost j hj) (hmom j hj)
    have ha := campbell_arrival_bound μ X (k (j+1)) T (m j) M (hcountM j hj) (hcamp j hj)
    have hma := mul_le_mul' (ENNReal.ofReal_le_ofReal (hint j hj)) (hlocal j hj)
    have h := capped_layer_probability μ X T M (k (j+1)) (m j) hi (ha.trans hma)
    change μ (EB j) ≤ _ at h
    rwa [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ C*4^j),
      ← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg (by positivity) (Real.exp_pos _).le),
      add_comm (texp j), ← add_one_mul, add_comm (C*4^j)] at h
  have htail : μ (⋃ j ∈ Finset.Ico L J, EB j) ≤
      ENNReal.ofReal ((1+C)*(24/(Real.log (3/2)*δ)^4)*(64/81)^L*(1-(64/81:ℝ))⁻¹) := by
    refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum fun j hj => hE j hj).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (by positivity) (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    let a := Real.log (3/2)*δ
    have ha : 0 < a := mul_pos (lt_of_lt_of_le (by norm_num) log_threeHalves_lower) hδ
    have hh (j : ℕ) := exponential_dyadic_envelope ha hC j
    have hsum := geometric_Ico (q := 64/81) (by norm_num) (by norm_num) L J
    calc
      _ ≤ ∑ j ∈ Finset.Ico L J, (1+C)*(24/a^4)*(64/81)^j := by
        apply sum_le_sum
        intro j hj
        simpa [texp,a,mul_assoc,neg_mul] using hh j
      _ = (1+C)*(24/a^4)*(∑ j ∈ Finset.Ico L J, (64/81)^j) := by rw [mul_sum]
      _ ≤ _ := by
        simpa [a,mul_assoc] using mul_le_mul_of_nonneg_left hsum
          (show 0 ≤ (1+C)*(24/a^4) by positivity)
  have hsub : {x | ∃ t ∈ Icc 0 T, budget < (X x).bigMass b t} ⊆
      EC ∪ ER ∪ EL ∪ (⋃ j ∈ Finset.Ico L J, EB j) := by
    rintro x ⟨t, ht, h⟩
    by_contra! hn
    simp only [Set.mem_union, not_or] at hn
    have hc : capped (X x) T M := Classical.byContradiction hn.1.1.1
    have hR : ∀ i ∈ (X x).active t, (X x).residual i t ≤ r := by
      intro i hi
      by_contra! hp
      obtain ⟨hj,hb,hl⟩ := mem_filter.mp hi
      exact hn.1.1.2 ⟨t, ht, i, mem_filter.mpr ⟨hj,hb,hl,hp⟩⟩
    have hzero : (X x).post (k L) t = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      exact fun hne => hn.1.2 ⟨t,ht,hne⟩
    have hL : ∀ j ∈ Finset.Ico L J, (((X x).post (k (j+1)) t).card : ℝ) ≤ m j+1 := by
      intro j hj
      by_contra! hp
      exact hn.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hc, t,ht,hp⟩⟩)
    apply h.not_ge
    apply original_dyadic_mass_budget (X x) ν hν hr hδ.le M L J hJ hR hzero
    intro j hj
    simpa [hm] using hL j hj
  refine (measure_mono hsub).trans ?_
  apply (measure_union_le _ _).trans
  apply add_le_add _ htail
  apply (measure_union_le _ _).trans
  exact add_le_add ((measure_union_le _ _).trans (add_le_add hcap hra)) hrl
end ZwartStationary
