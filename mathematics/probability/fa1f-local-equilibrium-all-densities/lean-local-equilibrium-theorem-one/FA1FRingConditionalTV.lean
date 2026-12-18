import FA1FRingBlocksGeometry
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators
noncomputable section
namespace FA1FLine
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] {B : Type*} [Fintype B]

theorem bernWeight_normalized (q : ℝ) : (∑ x : V→Bool, bernWeight q x)=1 := by
  simp only [bernWeight,←Fintype.prod_sum]
  simp [Fintype.sum_bool,spinWeight]

def blockHealthy (S : Finset V) (x : V→Bool) : Prop := ∀ i∈S,x i=false

private lemma healthy_prod_exact (q : ℝ) (S : Finset V) (x : V→Bool) :
    (if blockHealthy S x then bernWeight q x else 0) =
      ∏ i, if i∈S ∧ x i=true then 0 else spinWeight q (x i) := by
  by_cases H : blockHealthy S x
  · rw [if_pos H,bernWeight]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_neg]
    rintro ⟨hi,hi'⟩
    rw [H i hi] at hi'
    contradiction
  · rw [if_neg H]
    unfold blockHealthy at H
    push_neg at H
    obtain ⟨i,hi,hi'⟩ := H
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_pos ⟨hi,Bool.eq_true_of_not_eq_false hi'⟩

theorem actual_Bernoulli_block_healthy_mass (q : ℝ) (S : Finset V) :
    (∑ x : V→Bool, if blockHealthy S x then bernWeight q x else 0) = (1-q)^S.card := by
  simp_rw [healthy_prod_exact]
  rw [←Fintype.prod_sum (fun (i : V) (v : Bool)=> if i∈S ∧ v=true then (0:ℝ) else spinWeight q v)]
  have H (i : V) : (∑ v : Bool, if i∈S ∧ v=true then 0 else spinWeight q v) =
      if i∈S then 1-q else 1 := by
    rw [Fintype.sum_bool]
    by_cases E : i∈S <;> simp [spinWeight,E]
  simp only [H]
  rw [←Finset.prod_filter]
  simp

private lemma bernWeight_nonneg {q : ℝ} (hq : 0≤q) (hQ : q≤1) (x : V→Bool) :
    0≤bernWeight q x := Finset.prod_nonneg (fun i _=>spinWeight_nonneg hq hQ (x i))

private lemma bernWeight_mass_split (q : ℝ) (S : (V→Bool)→Prop) :
    (∑ x, if S x then bernWeight q x else 0) +
      (∑ x, if S x then 0 else bernWeight q x) =1 := by
  rw [←Finset.sum_add_distrib,←bernWeight_normalized (V:=V) q]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

theorem actual_bernConditional_signed_test {q : ℝ} (hq : 0<q) (hQ : q<1)
    (S : (V→Bool)→Prop) (H : ∃ x,S x) (f : FiniteObs (V→Bool)) :
    |(∑ x,conditionedBernWeight q S x * f x)-(∑ x,bernWeight q x*f x)| ≤
      2*‖f‖*(∑ x,if S x then 0 else bernWeight q x) := by
  let a := ∑ x,if S x then bernWeight q x else 0
  let b := ∑ x,if S x then 0 else bernWeight q x
  have ha : 0<a := by
    obtain ⟨x,hx⟩ := H
    exact (show 0<(if S x then bernWeight q x else 0) by simp [hx,bernWeight_pos hq hQ x]).trans_le
      (Finset.single_le_sum (f:=fun y=>if S y then bernWeight q y else 0)
        (fun y _=>by by_cases hy : S y <;> simp [hy,bernWeight_nonneg hq.le hQ.le]) (Finset.mem_univ x))
  have hb : 0≤b := Finset.sum_nonneg (fun y _=>by by_cases hy : S y <;> simp [hy,bernWeight_nonneg hq.le hQ.le])
  have hab : a+b=1 := bernWeight_mass_split q S
  let E := ∑ x,conditionedBernWeight q S x * f x
  let F := ∑ x,if S x then 0 else bernWeight q x*f x
  have cond (x : V→Bool) : 0≤conditionedBernWeight q S x := by
    by_cases hx : S x
    · exact show 0≤(if S x then bernWeight q x/a else 0) from by
        rw [if_pos hx]; exact div_nonneg (bernWeight_nonneg hq.le hQ.le _) ha.le
    · simp [conditionedBernWeight,hx]
  have EH : |E|≤‖f‖ := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ x,conditionedBernWeight q S x*‖f‖ := by
        apply Finset.sum_le_sum
        intro x _
        rw [abs_mul,abs_of_nonneg (cond x)]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm f x) (cond x)
      _ = _ := by rw [←Finset.sum_mul,conditionedBernWeight_normalized hq hQ S H,one_mul]
  have FH : |F|≤b*‖f‖ := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    unfold b
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : S x
    · simp [hx]
    · simp only [hx,if_false,abs_mul,abs_of_nonneg (bernWeight_nonneg hq.le hQ.le x)]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm f x)
        (bernWeight_nonneg hq.le hQ.le _)
  have claim : (∑ x,bernWeight q x*f x)=a*E+F := by
    unfold E F
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : S x
    · change bernWeight q x*f x = a*((if S x then bernWeight q x/a else 0)*f x)+_
      rw [if_pos hx,if_pos hx]
      field_simp
      ring
    · simp [conditionedBernWeight,hx]
  change |E-(∑ x,bernWeight q x*f x)|≤2*‖f‖*b
  rw [claim,show E-(a*E+F)=b*E-F by rw [show b=1-a by linarith only [hab]]; ring]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg hb]
  linarith only [mul_le_mul_of_nonneg_left EH hb,FH]

theorem actual_bern_nonempty_blocks_TV {q : ℝ} (hq : 0<q) (hQ : q<1)
    (blocks : B→Finset V) (H : ∀ b,(blocks b).Nonempty) (f : FiniteObs (V→Bool)) :
    |(∑ x,conditionedBernWeight q (allBlocksNonempty blocks) x * f x)-
      (∑ x,bernWeight q x*f x)| ≤ 2*‖f‖*(∑ b,(1-q)^(blocks b).card) := by
  have F : ∃ x, allBlocksNonempty blocks x := ⟨fun _=>true,fun b=>
    let ⟨i,hi⟩ := H b; ⟨i,hi,rfl⟩⟩
  apply (actual_bernConditional_signed_test hq hQ _ F f).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have Hx (x : V→Bool) : (if allBlocksNonempty blocks x then 0 else bernWeight q x)≤
      ∑ b,if blockHealthy (blocks b) x then bernWeight q x else 0 := by
    have W := bernWeight_nonneg hq.le hQ.le x
    split
    · exact Finset.sum_nonneg (fun b _=>by split <;> simp [W])
    · rename_i K
      unfold allBlocksNonempty at K
      push_neg at K
      obtain ⟨b,hb⟩ := K
      have Hb : blockHealthy (blocks b) x := by
        intro i hi
        have hx := hb i hi
        cases e : x i <;> simp_all
      exact (show bernWeight q x=(if blockHealthy (blocks b) x then bernWeight q x else 0) by simp [Hb]).le.trans
        (Finset.single_le_sum (f:=fun i=>if blockHealthy (blocks i) x then bernWeight q x else 0)
          (fun i _=>by by_cases hi : blockHealthy (blocks i) x <;> simp [hi,W]) (Finset.mem_univ b))
  refine (Finset.sum_le_sum (fun x _=>Hx x)).trans_eq ?_
  rw [Finset.sum_comm]
  simp only [actual_Bernoulli_block_healthy_mass]

#print axioms actual_bern_nonempty_blocks_TV
end FA1FLine
