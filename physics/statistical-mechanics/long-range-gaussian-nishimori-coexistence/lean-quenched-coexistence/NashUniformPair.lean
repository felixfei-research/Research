import NashSiteRecurrence
import NashProductGauge
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

section Transfer
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (L R : E → V)

lemma single_pair_transfer (m : E→ℝ) (est : (E→ℝ)→Spin V) (he : Measurable est) (i j : V) :
    (pairExpected L R m est i j)^2 ≤ ∫ y,gibbsPair L R m y i j ∂gaussianVector m := by
  letI : Nonempty V := ⟨i⟩
  let A := pairExpected L R m est i j
  let T := fun y => gibbsPair L R m y i j
  let g := fun y => pair (est y) i j
  have ht : Measurable T := gibbsPair_measurable L R m i j
  have hg : Measurable g := (measurable_of_finite (fun s : Spin V => pair s i j)).comp he
  have h₁ y : |T y|≤1 := gibbsPair_abs_le_one L R m y i j
  have h₂ y : |g y|=1 := pair_abs _ _ _
  have H₁ s : Integrable (fun y => T y^2) (plantedObservationLaw L R m s) :=
    plantedIntBound L R m s (ht.pow_const _) (B:=1) (fun y => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h₁ y))
  have H := plantedMono L R m
    (fun s => plantedIntBound L R m s ((ht.mul hg).const_mul (2*A)) (B:=|2*A|)
      (fun y => by rw [abs_mul (2*A),abs_mul (T y),h₂,mul_one]; exact mul_le_of_le_one_right (abs_nonneg _) (h₁ y)))
    (fun s => (H₁ s).add (integrable_const (A^2)))
    (F:=fun _ y => (2*A)*(T y*g y)) (G:=fun _ y => T y^2+A^2)
    (fun _ y => by
      have hsq : (g y)^2 = 1 := pair_sq (est y) i j
      have Q : (T y-A*g y)^2 = T y^2 + A^2*(g y)^2 - (2*A)*(T y*g y) := by ring
      rw [hsq,mul_one] at Q
      linarith [sq_nonneg (T y-A*g y)])
  rw [planted_const_mul,planted_add_const L R m (A^2) _ H₁,
      actual_nishimori_second_moment,← actual_posterior_test L R m i j hg (fun y=>(h₂ y).le)] at H
  change 2*A*A ≤ _ at H
  change A^2≤_
  linarith
end Transfer

lemma badProb_geom (i : ℕ) : badProb i ≤ (1/1024:ℝ)*(1/2)^i := by
  have h₂ : -10*((i:ℝ)+1)^2 ≤ -10-(i:ℝ) := by nlinarith [sq_nonneg (i:ℝ)]
  have ee : Real.exp (-1)≤(1/2:ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
  apply (Real.exp_le_exp.mpr h₂).trans
  have hE : Real.exp (-10-(i:ℝ)) = Real.exp (-1)^10 * Real.exp (-1)^i := by
    rw [show (-10:ℝ)-(i:ℝ) = (10:ℕ)*(-1)+(i:ℕ)*(-1) by ring,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
  rw [hE]
  have m := mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le ee 10)
     (pow_le_pow_left₀ (Real.exp_pos _).le ee i) (by positivity) (by positivity)
  norm_num at m ⊢
  exact m

lemma siteBudget_upper (k : ℕ) : siteBudget k ≤ ENNReal.ofReal (1/256) := by
  have B (i : ℕ) : badProb i + badProb (i+1) ≤ (1/512:ℝ)*(1/2)^i := by
    have U := badProb_geom i
    have V := badProb_geom (i+1)
    rw [pow_succ] at V
    linarith [show 0≤(1/2:ℝ)^i by positivity]
  have E (k : ℕ) : (∑ i ∈ Finset.range k,(1/2:ℝ)^i) = 2-2*(1/2:ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  have Q : ∑ i ∈ Finset.range k,(1/2:ℝ)^i ≤ 2 := by
    rw [E]
    have X : 0≤(1/2:ℝ)^k := by positivity
    linarith
  unfold siteBudget
  calc
    _ ≤ ∑ i ∈ Finset.range k, ENNReal.ofReal ((1/512:ℝ)*(1/2)^i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← ENNReal.ofReal_add (show 0≤badProb i from (Real.exp_pos _).le)
        (show 0≤badProb (i+1) from (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (B i)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _=>by positivity),← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal (by linarith)

def pairWrong {n : ℕ} (est : (LocalEdge n→ℝ)→Spin (Fin n))
    (x : Spin (Fin n)) (i j : Fin n) : Set (LocalEdge n→ℝ) :=
  {y | pair (est y) i j ≠ pair x i j}

lemma pairWrong_subset_siteWrong {n : ℕ} (est : (LocalEdge n→ℝ)→Spin (Fin n))
    (x : Spin (Fin n)) (i j : Fin n) :
    pairWrong est x i j ⊆ siteWrong est x i ∪ siteWrong est x j := by
  intro y hy
  by_contra H
  have h₁ : corrSpin (est y) x i=x i := not_ne_iff.mp (fun h=>H (Or.inl h))
  have h₂ : corrSpin (est y) x j=x j := not_ne_iff.mp (fun h=>H (Or.inr h))
  have E : pair (est y) i j = pair (corrSpin (est y) x) i j := by
    unfold pair
    simp only [corrSpin]
    cases truthFlip (est y) x <;> cases est y i <;> cases est y j <;> norm_num [orientedBool,sign]
  exact hy (E.trans (by simp [pair,h₁,h₂]))

lemma pair_pointwise_integral {n : ℕ} (est : (LocalEdge n→ℝ)→Spin (Fin n))
    (he : Measurable est) (x : Spin (Fin n)) (i j : Fin n)
    (μ : Measure (LocalEdge n→ℝ)) [IsProbabilityMeasure μ] :
    (∫ y,pair x i j * pair (est y) i j ∂μ) = 1-2*μ.real (pairWrong est x i j) := by
  have hm : MeasurableSet (pairWrong est x i j) :=
    he (MeasurableSet.of_discrete : MeasurableSet {a : Spin (Fin n) | pair a i j ≠ pair x i j})
  have E (y : LocalEdge n→ℝ) :
      pair x i j*pair (est y) i j = 1 - (pairWrong est x i j).indicator (fun _=> (2:ℝ)) y := by
    by_cases H : y ∈ pairWrong est x i j
    · rw [indicator_of_mem H]
      change pair (est y) i j ≠ pair x i j at H
      unfold pair at H ⊢
      cases hxi : x i <;> cases hxj : x j <;> cases hei : est y i <;> cases hej : est y j
      all_goals (try norm_num [sign,hxi,hxj,hei,hej] at H) <;> norm_num [sign,hxi,hxj,hei,hej]
    · rw [indicator_of_notMem H,sub_zero]
      have hh : pair (est y) i j=pair x i j := not_ne_iff.mp H
      rw [hh,← pow_two,pair_sq]
  simp_rw [E]
  rw [integral_sub (integrable_const _) ((integrable_const _).indicator hm),
    integral_indicator hm,integral_const,integral_const]
  simp [smul_eq_mul,measureReal_univ_eq_one, mul_comm]

set_option maxHeartbeats 1000000 in
/-- Uniform finite-volume pair lower bound on every full multiscale block, including endpoints. -/
theorem physical_full_block_pair_nonzero {α β : ℝ} (ha : 0≤α) (hb : 0≤β)
    (h : ∀ k,neededTailLog k≤β^2*edgeScale α k) (k : ℕ)
    (i j : Fin (length k)) :
    (1/4:ℝ) ≤ ∫ y,physicalGibbs β y i j ∂physicalLaw (length k) α β := by
  let n := length k
  let m := standardMean (n:=n) α β
  let est := blockEstimator α k
  have he : Measurable est := blockEstimator_measurable α k
  have HB (x : Spin (Fin n)) : (1/2:ℝ) ≤
      ∫ y,pair x i j*pair (est y) i j ∂plantedObservationLaw edgeLeft edgeRight m x := by
    have hm : plantedObservationLaw edgeLeft edgeRight m x=gaussianVector (blockMean α β x) := plantedLaw_eq α β x
    rw [pair_pointwise_integral est he,hm]
    have H₁ := (measure_mono (μ:=gaussianVector (blockMean α β x)) (pairWrong_subset_siteWrong est x i j)).trans (measure_union_le _ _)
    have H₂ := add_le_add (actual_site_error ha hb h k x i) (actual_site_error ha hb h k x j)
    have H₃ := H₁.trans (H₂.trans (add_le_add (siteBudget_upper k) (siteBudget_upper k)))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at H₃
    have H₄ := ENNReal.toReal_mono ENNReal.ofReal_ne_top H₃
    rw [ENNReal.toReal_ofReal (by positivity)] at H₄
    change (gaussianVector (blockMean α β x)).real (pairWrong est x i j)≤_ at H₄
    linarith
  have HM : (1/2:ℝ)≤pairExpected edgeLeft edgeRight m est i j := by
    unfold pairExpected plantedMean
    have hp : 0<(Fintype.card (Spin (Fin n)):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    apply (le_div_iff₀ hp).mpr
    have S := Finset.sum_le_sum (s:=Finset.univ) (fun x _=>HB x)
    simpa [mul_comm] using S
  have U := single_pair_transfer edgeLeft edgeRight m est he i j
  have M := (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) HM 2).trans U
  have B := physicalLaw_actual n α β
  change (1/4:ℝ) ≤ ∫ y,gibbsPair edgeLeft edgeRight (fun _=>β) y i j ∂physicalLaw n α β
  rw [← B.map_eq, integral_map B.measurable.aemeasurable
    (gibbsPair_measurable edgeLeft edgeRight (fun _=>β) i j).aestronglyMeasurable]
  change (1/4:ℝ) ≤ ∫ y,physicalGibbs β (fun e=>amplitude α e*y e) i j ∂gaussianVector m
  simp_rw [physical_gibbs_eq]
  norm_num at M ⊢
  exact M

#print axioms physical_full_block_pair_nonzero
end NishimoriCoexistence
