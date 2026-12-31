import FA1FPrefixMartingale
noncomputable section
open scoped BigOperators
namespace FA1FLine

def coordProduct {X : Type*} {k : ℕ} (s : Finset (Fin k)) (g : X→ℝ) (x : Fin k→X) : ℝ :=
  ∏ i∈s,g (x i)

theorem coordProduct_update_outside {X : Type*} {k : ℕ} (s : Finset (Fin k))
    (g : X→ℝ) (i : Fin k) (hi : i∉s) (x : Fin k→X) (y : X) :
    coordProduct s g (Function.update x i y)=coordProduct s g x := by
  apply Finset.prod_congr rfl;intro j hj
  have hji : j≠i := fun E=>hi (E ▸ hj)
  rw [Function.update_of_ne hji]

theorem avgOn_coordProduct {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ) (Hπ : ∑ x,π x=1)
    (s : Finset (Fin k)) (g : X→ℝ) :
    avgOn π s (coordProduct s g)=fun _=>(weightedMean π g)^s.card := by
  induction s using Finset.induction_on with
  | empty => funext x; simp [coordProduct]
  | insert i s hi ih =>
    have E : coordProduct (insert i s) g=(fun x=>g (x i))*coordProduct s g := by
      funext x;simp [coordProduct,Finset.prod_insert hi]
    rw [E,avgOn_insert π _ _ hi,avgOn_mul_of_fixed π s _ _
      (fun j hj x y=>by have hij : i≠j := fun H=>hi (H.symm ▸ hj); simp [Function.update_of_ne hij]),ih]
    funext x
    unfold coordAvg weightedMean
    simp [Finset.card_insert_of_notMem hi,pow_succ,mul_comm]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl;intro y _;ring

theorem avgOn_mask_contract {X : Type*} [Fintype X] {k : ℕ} (π : X→ℝ)
    (hπ : ∀ x,0≤π x) (Hπ : ∑ x,π x=1) (s : Finset (Fin k))
    (b f : (Fin k→X)→ℝ) (hb : ∀ x,b x=0∨b x=1)
    (r : ℝ) (hr : 0≤r) (H : avgOn π s b=fun _=>r) :
    prodNormSq π (avgOn π s (b*f)) ≤ r*prodNormSq π f := by
  have K (x : Fin k→X) : (avgOn π s (b*f) x)^2 ≤ r*avgOn π s (fun z=>f z^2) x := by
    have C := avgOn_cauchy π hπ Hπ s b (b*f) x
    have E1 : b*(b*f)=b*f := by
      funext z;rcases hb z with e|e <;> simp [e]
    have E2 : (fun z=>b z^2)=b := by
      funext z;rcases hb z with e|e <;> simp [e]
    rw [E1,E2,H] at C
    refine C.trans (mul_le_mul_of_nonneg_left (avgOn_monotone π hπ s _ _ ?_ x) hr)
    intro z
    rcases hb z with e|e
    · simpa [e] using sq_nonneg (f z)
    · simp [e]
  calc
    _ ≤ weightedMean (productWeight π k) (fun x=>r*avgOn π s (fun z=>f z^2) x) :=
      Finset.sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (K x) (productWeight_nonneg π hπ k x)
    _ = r*weightedMean (productWeight π k) (avgOn π s (fun z=>f z^2)) := by
      unfold weightedMean;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro x _;ring
    _ = _ := by rw [avgOn_mean_invariant π Hπ];rfl

#print axioms avgOn_coordProduct
#print axioms avgOn_mask_contract
end FA1FLine
