import FA1FSubsetAverages
noncomputable section
open scoped BigOperators
namespace FA1FLine

def prodNormSq {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (f : (Fin k→X)→ℝ) : ℝ :=
    weightedMean (productWeight π k) (fun x=>f x^2)

theorem prodNormSq_nonneg {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (hπ : ∀ x,0≤π x)
    (f : (Fin k→X)→ℝ) : 0≤prodNormSq π f :=
  Finset.sum_nonneg fun x _=>mul_nonneg (productWeight_nonneg π hπ k x) (sq_nonneg _)

theorem prodNormSq_add {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (f g : (Fin k→X)→ℝ) :
    prodNormSq π (f+g)=prodNormSq π f+prodNormSq π g+2*prodInner π f g := by
  unfold prodNormSq prodInner weightedMean
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro x _
  simp only [Pi.add_apply]
  ring

theorem prodNormSq_sub {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (f g : (Fin k→X)→ℝ) :
    prodNormSq π (f-g)=prodNormSq π f+prodNormSq π g-2*prodInner π f g := by
  unfold prodNormSq prodInner weightedMean
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro x _
  simp only [Pi.sub_apply]
  ring

theorem prodNormSq_smul {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (r : ℝ) (f : (Fin k→X)→ℝ) :
    prodNormSq π (r•f)=r^2*prodNormSq π f := by
  unfold prodNormSq weightedMean;rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro x _;simp only [Pi.smul_apply,smul_eq_mul];ring

theorem prodNormSq_add_bound {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (hπ : ∀ x,0≤π x)
    (f g : (Fin k→X)→ℝ) : prodNormSq π (f+g) ≤ 2*(prodNormSq π f+prodNormSq π g) := by
  unfold prodNormSq weightedMean
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum;intro x _
  simp only [Pi.add_apply]
  have H := mul_le_mul_of_nonneg_left (show (f x+g x)^2≤2*(f x^2+g x^2) by nlinarith [sq_nonneg (f x-g x)])
    (productWeight_nonneg π hπ k x)
  convert H using 1 <;> ring

theorem avgOn_nonneg {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (hπ : ∀ x,0≤π x)
    (Hπ : ∑ x,π x=1) (s : Finset (Fin k)) (f : (Fin k→X)→ℝ) (hf : ∀ x,0≤f x) (x : Fin k→X) :
    0≤avgOn π s f x := by
  have H := avgOn_monotone π hπ s (fun _=>0) f hf x
  rwa [avgOn_const π Hπ] at H

theorem avgOn_mul_of_fixed {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (s : Finset (Fin k)) (f g : (Fin k→X)→ℝ)
    (h : ∀ i∈s,∀ x y,g (Function.update x i y)=g x) :
    avgOn π s (g*f)=g*avgOn π s f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ j∈s,∀ x y,g (Function.update x j y)=g x := fun j hj=>h j (Finset.mem_insert_of_mem hj)
    rw [avgOn_insert π _ _ hi,avgOn_insert π _ _ hi,ih h']
    funext x
    unfold coordAvg
    rw [Pi.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro y _
    rw [Pi.mul_apply,h i (Finset.mem_insert_self _ _)]
    ring

theorem avgOn_cauchy {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (hπ : ∀ x,0≤π x)
    (Hπ : ∑ x,π x=1) (s : Finset (Fin k)) (f g : (Fin k→X)→ℝ) (x : Fin k→X) :
    (avgOn π s (f*g) x)^2 ≤ avgOn π s (fun z=>f z^2) x*avgOn π s (fun z=>g z^2) x := by
  let A := avgOn π s (fun z=>f z^2) x
  let B := avgOn π s (fun z=>g z^2) x
  let C := avgOn π s (f*g) x
  have hA : 0≤A := avgOn_nonneg π hπ Hπ s _ (fun z=>sq_nonneg _) x
  have hB : 0≤B := avgOn_nonneg π hπ Hπ s _ (fun z=>sq_nonneg _) x
  have Q (r : ℝ) : 0≤A-2*r*C+r^2*B := by
    have E : (fun z=>(f z-r*g z)^2) = (fun z=>f z^2) - (2*r)•(f*g) + r^2•(fun z=>g z^2) := by
      funext z;simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul];ring
    have H := avgOn_nonneg π hπ Hπ s (fun z=>(f z-r*g z)^2) (fun z=>sq_nonneg _) x
    rw [E,avgOn_add,avgOn_sub,avgOn_smul,avgOn_smul] at H
    exact H
  change C^2≤A*B
  by_cases hB0 : B=0
  · rw [hB0,mul_zero]
    by_cases hC : C=0
    · simp [hC]
    have K := Q ((A+1)/(2*C))
    rw [hB0,mul_zero,add_zero] at K
    have E : 2*((A+1)/(2*C))*C=A+1 := by field_simp
    rw [E] at K
    linarith
  have HB : 0<B := lt_of_le_of_ne hB (Ne.symm hB0)
  have K := Q (C/B)
  have L := mul_le_mul_of_nonneg_left K HB.le
  rw [mul_zero] at L
  have E : B*(A-2*(C/B)*C+(C/B)^2*B)=A*B-C^2 := by field_simp;ring
  rw [E] at L
  linarith

theorem avgOn_normSq_contract {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (hπ : ∀ x,0≤π x)
    (Hπ : ∑ x,π x=1) (s : Finset (Fin k)) (f : (Fin k→X)→ℝ) :
    prodNormSq π (avgOn π s f)≤prodNormSq π f := by
  have K (x : Fin k→X) : (avgOn π s f x)^2≤avgOn π s (fun z=>f z^2) x := by
    have H := avgOn_cauchy π hπ Hπ s f (fun _=>1) x
    have E : f*(fun _=>1) = f := by funext z;simp
    rw [E] at H
    simpa [avgOn_const π Hπ] using H
  calc
    _ ≤ weightedMean (productWeight π k) (avgOn π s (fun z=>f z^2)) :=
      Finset.sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (K x) (productWeight_nonneg π hπ k x)
    _ = _ := avgOn_mean_invariant π Hπ s _

theorem coordDifference_contract {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (hπ : ∀ x,0≤π x)
    (Hπ : ∑ x,π x=1) (i : Fin k) (f : (Fin k→X)→ℝ) :
    prodNormSq π (f-coordAvg π i f)≤prodNormSq π f := by
  have E := coordAvg_orthogonal π Hπ i f f
  have F : (f-coordAvg π i f)+coordAvg π i f=f := by abel
  have P := prodNormSq_add π (f-coordAvg π i f) (coordAvg π i f)
  rw [F,E,mul_zero,add_zero] at P
  linarith [prodNormSq_nonneg π hπ (coordAvg π i f)]

#print axioms avgOn_cauchy
#print axioms avgOn_normSq_contract
#print axioms coordDifference_contract
end FA1FLine
