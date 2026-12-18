import TFIMIsingCycle
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SignedTFIM
open scoped BigOperators

noncomputable def pairProbability (w : Bool → Bool → ℝ) (ab : Bool × Bool) : ℝ :=
  w ab.1 ab.2/pairNormalizer w

noncomputable def productPairMarginals (w : Bool → Bool → ℝ) (ab : Bool × Bool) : ℝ :=
  ((w ab.1 true+w ab.1 false)/pairNormalizer w)*((w true ab.2+w false ab.2)/pairNormalizer w)

theorem pairProbability_vs_independent (w : Bool → Bool → ℝ) (hw : ∀ a b, 0 < w a b)
    (ab : Bool × Bool) :
    |pairProbability w ab-productPairMarginals w ab| = |binaryPairCovariance w|/4 := by
  have hz : 0 < pairNormalizer w := by
    unfold pairNormalizer
    linarith [hw true true,hw true false,hw false true,hw false false]
  obtain ⟨a,b⟩ := ab
  have H : pairProbability w (a,b)-productPairMarginals w (a,b) =
    (if a=b then binaryPairCovariance w else -binaryPairCovariance w)/4 := by
    cases a <;> cases b <;> unfold pairProbability productPairMarginals binaryPairCovariance <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false,if_true,if_false] <;>
      field_simp [hz.ne'] <;> unfold pairNormalizer <;> ring
  rw [H,abs_div,abs_of_pos (by norm_num : 0 < (4:ℝ))]
  congr 1
  split <;> simp

theorem pairProbability_unit (w : Bool → Bool → ℝ) (hw : ∀ a b, 0 < w a b)
    (ab : Bool × Bool) :
    pairProbability w ab ∈ Set.Icc (0:ℝ) 1 ∧ productPairMarginals w ab ∈ Set.Icc (0:ℝ) 1 := by
  have hz : 0 < pairNormalizer w := by
    unfold pairNormalizer
    linarith [hw true true,hw true false,hw false true,hw false false]
  obtain ⟨a,b⟩ := ab
  have H (r : Bool) : 0 ≤ (w r true+w r false)/pairNormalizer w ∧
    (w r true+w r false)/pairNormalizer w ≤ 1 := by
    refine ⟨div_nonneg (add_nonneg (hw _ _).le (hw _ _).le) hz.le,(div_le_iff₀ hz).mpr ?_⟩
    cases r <;> unfold pairNormalizer <;> linarith [hw true true,hw true false,hw false true,hw false false]
  have G (s : Bool) : 0 ≤ (w true s+w false s)/pairNormalizer w ∧
    (w true s+w false s)/pairNormalizer w ≤ 1 := by
    refine ⟨div_nonneg (add_nonneg (hw _ _).le (hw _ _).le) hz.le,(div_le_iff₀ hz).mpr ?_⟩
    cases s <;> unfold pairNormalizer <;> linarith [hw true true,hw true false,hw false true,hw false false]
  refine ⟨⟨div_nonneg (hw _ _).le hz.le,(div_le_iff₀ hz).mpr ?_⟩,?_⟩
  · cases a <;> cases b <;> unfold pairNormalizer <;> linarith [hw true true,hw true false,hw false true,hw false false]
  · exact ⟨mul_nonneg (H a).1 (G b).1, (mul_le_of_le_one_left (G b).1 (H a).2).trans (G b).2⟩

theorem abs_prod_diff_of_unit {I : Type*} (s : Finset I) (p q : I → ℝ)
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i ∈ s, q i ∈ Set.Icc (0:ℝ) 1) :
    |(∏ i ∈ s, p i)-(∏ i ∈ s, q i)| ≤ ∑ i ∈ s, |p i-q i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hps : ∀ j ∈ s, p j ∈ Set.Icc (0:ℝ) 1 := fun j hj => hp j (Finset.mem_insert_of_mem hj)
    have hqs : ∀ j ∈ s, q j ∈ Set.Icc (0:ℝ) 1 := fun j hj => hq j (Finset.mem_insert_of_mem hj)
    have hp' := hp i (Finset.mem_insert_self i s)
    have hq' := hq i (Finset.mem_insert_self i s)
    have hP : 0 ≤ ∏ j ∈ s, p j := Finset.prod_nonneg fun j hj => (hps j hj).1
    have hP1 : (∏ j ∈ s, p j) ≤ 1 := Finset.prod_le_one (fun j hj => (hps j hj).1) (fun j hj => (hps j hj).2)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    rw [show p i*(∏ j ∈ s, p j)-q i*(∏ j ∈ s, q j) =
      (p i-q i)*(∏ j ∈ s, p j)+q i*((∏ j ∈ s, p j)-(∏ j ∈ s, q j)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hP,abs_of_nonneg hq'.1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hP1)
      ((mul_le_of_le_one_left (abs_nonneg _) hq'.2).trans (ih hps hqs))

theorem directConditional_productCovariance_bound {N : Type*} [Fintype N] [DecidableEq N]
    (w : N → Bool → Bool → ℝ) (hw : ∀ i a b, 0 < w i a b)
    (H : (N → Bool × Bool) → ℝ) (M : ℝ) (hH : ∀ ab, |H ab| ≤ M) (hM : 0 ≤ M) :
    |∑ ab, H ab*((∏ i, pairProbability (w i) (ab i))-
      (∏ i, productPairMarginals (w i) (ab i)))| ≤
       (Fintype.card (N → Bool × Bool) : ℝ)*(M*(∑ i, |binaryPairCovariance (w i)|/4)) := by
  calc
    _ ≤ ∑ ab, |H ab*((∏ i, pairProbability (w i) (ab i))-
      (∏ i, productPairMarginals (w i) (ab i)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ab : N → Bool × Bool, M*(∑ i, |binaryPairCovariance (w i)|/4) := by
      apply Finset.sum_le_sum
      intro ab _
      rw [abs_mul]
      apply mul_le_mul (hH ab) _ (abs_nonneg _) hM
      simpa only [pairProbability_vs_independent _ (hw _)] using
        abs_prod_diff_of_unit Finset.univ (fun i => pairProbability (w i) (ab i))
          (fun i => productPairMarginals (w i) (ab i))
          (fun i _ => (pairProbability_unit _ (hw i) _).1) (fun i _ => (pairProbability_unit _ (hw i) _).2)
    _ = _ := by simp

#print axioms directConditional_productCovariance_bound
end SignedTFIM
