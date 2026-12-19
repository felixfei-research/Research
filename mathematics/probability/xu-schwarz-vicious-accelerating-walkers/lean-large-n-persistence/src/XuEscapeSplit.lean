import XuConditionalOrdering
import XuGaussianEscape
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace XuLargeN

noncomputable def insideLabels {n : ℕ} (x : Fin n → ℝ) (R : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => |x i| ≤ R)

noncomputable def fastRows {n : ℕ} (x : ℕ → Fin n → ℝ) (R : ℝ) (m l : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun j => l ≤ (insideLabels (x j) R).card)

noncomputable def centeredSampleEnergy {n : ℕ} (x mean : ℕ → Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ∑ i, (x j i - mean j i)^2

theorem row_escape_energy {n l : ℕ} (x a : Fin n → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i, |a i| ≤ R/2)
    (hsmall : (insideLabels x R).card < l) (hl : l ≤ n/2) :
    (n:ℝ)*R^2/8 ≤ ∑ i, (x i-a i)^2 := by
  classical
  let Out := Finset.univ.filter (fun i : Fin n => ¬ |x i| ≤ R)
  have hcard : (insideLabels x R).card + Out.card = n := by
    simpa [insideLabels,Out] using Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin n)) (fun i => |x i| ≤ R) (fun _ => (1:ℕ))
  have hOut : (n:ℝ)/2 ≤ Out.card := by
    have hn : n ≤ 2*Out.card := by omega
    have hn' : (n:ℝ) ≤ 2*Out.card := by exact_mod_cast hn
    linarith
  have hlocal (i : Fin n) (hi : i ∈ Out) : (R/2)^2 ≤ (x i-a i)^2 := by
    have hxi := lt_of_not_ge ((Finset.mem_filter.mp hi).2)
    have ht := abs_sub_abs_le_abs_sub (x i) (a i)
    have hh : R/2 ≤ |x i-a i| := by linarith [ha i]
    simpa [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ R/2) hh 2
  calc
    _ = ((n:ℝ)/2)*(R/2)^2 := by ring
    _ ≤ (Out.card:ℝ)*(R/2)^2 := mul_le_mul_of_nonneg_right hOut (sq_nonneg _)
    _ = ∑ i ∈ Out, (R/2)^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ Out, (x i-a i)^2 := Finset.sum_le_sum hlocal
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)

theorem escape_or_many_ordered {Ω : Type*} {n l : ℕ}
    (X : ℕ → Ω → Fin n → ℝ) (a : ℕ → Fin n → ℝ)
    (m : ℕ) {R : ℝ} (hR : 0 ≤ R) (ha : ∀ j i, |a j i| ≤ R/2) (hl : l ≤ n/2)
    (ω : Ω) (horder : ∀ j ∈ Finset.range m, StrictMono (X j ω)) :
    (m:ℝ)*n*R^2/16 ≤ centeredSampleEnergy (fun j => X j ω) a m ∨
      ω ∈ atLeastGrid (cheapOrderedSample X l R) m (m/2) := by
  classical
  let A := fastRows (fun j => X j ω) R m l
  by_cases hA : m/2 ≤ A.card
  · right
    refine ⟨A, Finset.filter_subset .., hA, ?_⟩
    simp only [gridMeet,mem_iInter]
    intro j hj
    obtain ⟨hjr,hcj⟩ := Finset.mem_filter.mp hj
    apply physical_ordered_occupancy_mem X l R j ω (horder j hjr)
    refine ⟨insideLabels (X j ω) R, hcj, ?_⟩
    intro i hi
    have h := abs_le.mp ((Finset.mem_filter.mp hi).2)
    exact h
  · left
    let B := (Finset.range m).filter fun j => ¬ l ≤ (insideLabels (X j ω) R).card
    have hc : A.card + B.card = m := by
      simpa [A,B,fastRows] using Finset.sum_filter_add_sum_filter_not
        (Finset.range m) (fun j => l ≤ (insideLabels (X j ω) R).card) (fun _ => (1:ℕ))
    have hbc : (m:ℝ)/2 ≤ B.card := by
      have hn : m ≤ 2*B.card := by omega
      have hn' : (m:ℝ) ≤ 2*B.card := by exact_mod_cast hn
      linarith
    calc
      _ = ((m:ℝ)/2)*((n:ℝ)*R^2/8) := by ring
      _ ≤ (B.card:ℝ)*((n:ℝ)*R^2/8) := mul_le_mul_of_nonneg_right hbc (by positivity)
      _ = ∑ _j ∈ B, (n:ℝ)*R^2/8 := by simp [nsmul_eq_mul,mul_div_assoc]
      _ ≤ ∑ j ∈ B, ∑ i, (X j ω i - a j i)^2 :=
        Finset.sum_le_sum (fun j hj => row_escape_energy _ _ hR (ha j)
          (lt_of_not_ge (Finset.mem_filter.mp hj).2) hl)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (by intros; positivity)


noncomputable def orderingRate (n l : ℕ) (R : ℝ) (v : ℝ≥0) : ℝ≥0∞ :=
  2^n * ((ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹)*ENNReal.ofReal (2*R))^l /
      (l.factorial : ℝ≥0∞))

theorem ordered_sample_probability_upper {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n l m : ℕ} (X : ℕ → Ω → Fin n → ℝ)
    (a : ℕ → Fin n → ℝ) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (ha : ∀ j i, |a j i| ≤ R/2) (hl : l ≤ n/2)
    {v : ℝ≥0} (hv : v ≠ 0) (hq : orderingRate n l R v ≤ 1)
    (hQ : Measurable fun ω => centeredSampleEnergy (fun j => X j ω) a m)
    (hGaussianMoment :
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((δ/24)*centeredSampleEnergy (fun j => X j ω) a m)) ∂μ)
        ≤ ENNReal.ofReal (Real.exp ((δ/12)*m*n)))
    (mean : ℕ → {S : Finset (Fin n) // S.card = l} → Ω → Fin l → ℝ)
    (hGaussLaw : ∀ j (s : Finset ℕ), (∀ i ∈ s, i < j) → ∀ S,
      μ (occurrenceSubset X R j S ∩ gridMeet (cheapOrderedSample X l R) s) =
      ∫⁻ ω in gridMeet (cheapOrderedSample X l R) s,
        (Measure.pi (fun i => gaussianReal (mean j S ω i) v))
          (orderedBox R (Equiv.refl (Fin l))) ∂μ) :
    μ {ω | ∀ j ∈ Finset.range m, StrictMono (X j ω)} ≤
      ENNReal.ofReal (Real.exp ((δ/12)*m*n - (δ/24)*((m:ℝ)*n*R^2/16))) +
      2^m*(orderingRate n l R v)^(m/2) := by
  let Q : Ω → ℝ := fun ω => centeredSampleEnergy (fun j => X j ω) a m
  let E := cheapOrderedSample X l R
  have hinc : {ω | ∀ j ∈ Finset.range m, StrictMono (X j ω)} ⊆
      {ω | (m:ℝ)*n*R^2/16 ≤ Q ω} ∪ atLeastGrid E m (m/2) :=
    fun ω hω => escape_or_many_ordered X a m hR ha hl ω hω
  refine (measure_mono hinc).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact quadratic_escape_tail μ Q hQ (δ/24) _ _ (by positivity) hGaussianMoment
  · apply many_grid_hits_bound μ E _ hq _ m (m/2)
    intro j s hjs
    exact conditional_cheap_ordered_sample μ X R hv j _ (mean j) (hGaussLaw j s hjs)

end XuLargeN
