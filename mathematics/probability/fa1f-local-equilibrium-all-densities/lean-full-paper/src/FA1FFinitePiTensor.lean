import FA1FFiniteProductInequality
noncomputable section
open scoped BigOperators
namespace FA1FLine

def productWeight {X : Type*} (π : X→ℝ) (k : ℕ) (z : Fin k→X) : ℝ := ∏ i,π (z i)

theorem productWeight_nonneg {X : Type*} (π : X→ℝ) (hπ : ∀ x,0≤π x)
    (k : ℕ) (z : Fin k→X) : 0≤productWeight π k z :=
  Finset.prod_nonneg fun i _=>hπ (z i)

theorem productWeight_cons {X : Type*} (π : X→ℝ) (k : ℕ) (x : X) (z : Fin k→X) :
    productWeight π (k+1) (Fin.cons x z) = π x*productWeight π k z := by
  unfold productWeight
  rw [Fin.prod_univ_succ]
  simp

theorem weightedMean_pi_succ {X : Type*} [Fintype X] (π : X→ℝ) (k : ℕ)
    (f : (Fin (k+1)→X)→ℝ) :
    weightedMean (productWeight π (k+1)) f =
      weightedMean π (fun x=>weightedMean (productWeight π k) (fun z=>f (Fin.cons x z))) := by
  have E : weightedMean (productWeight π (k+1)) f =
      weightedMean (fun p:X×(Fin k→X)=>π p.1*productWeight π k p.2) (fun p=>f (Fin.cons p.1 p.2)) := by
    unfold weightedMean
    exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1)=>X))
      (fun p=>π p.1*productWeight π k p.2*f (Fin.cons p.1 p.2))
      (fun z=>productWeight π (k+1) z*f z) (fun p=>by change π p.1*productWeight π k p.2*f (Fin.cons p.1 p.2) = productWeight π (k+1) (Fin.cons p.1 p.2)*f (Fin.cons p.1 p.2); rw [productWeight_cons])).symm
  rw [E,weightedMean_product π (productWeight π k) (fun x z=>f (Fin.cons x z))]

theorem productWeight_normalized {X : Type*} [Fintype X] (π : X→ℝ)
    (Hπ : ∑ x,π x=1) (k : ℕ) : ∑ z,productWeight π k z=1 := by
  induction k with
  | zero => simp [productWeight]
  | succ k ih =>
    have E := weightedMean_pi_succ π k (fun _=>1)
    simpa [weightedMean,ih,Hπ] using E

theorem weightedEntropy_pi_succ {X : Type*} [Fintype X] (π : X→ℝ) (k : ℕ)
    (f : (Fin (k+1)→X)→ℝ) :
    weightedEntropy (productWeight π (k+1)) f =
      weightedEntropy (fun p:X×(Fin k→X)=>π p.1*productWeight π k p.2)
        (fun p=>f (Fin.cons p.1 p.2)) := by
  unfold weightedEntropy
  change weightedMean _ (fun z=>f z*Real.log (f z)) -
    weightedMean _ f*Real.log (weightedMean _ f) =
    weightedMean _ (fun p:X×(Fin k→X)=>f (Fin.cons p.1 p.2)*Real.log (f (Fin.cons p.1 p.2))) -
    weightedMean _ (fun p:X×(Fin k→X)=>f (Fin.cons p.1 p.2))*Real.log
      (weightedMean _ (fun p:X×(Fin k→X)=>f (Fin.cons p.1 p.2)))
  rw [weightedMean_pi_succ,weightedMean_pi_succ,
    weightedMean_product π (productWeight π k) (fun x z=>f (Fin.cons x z)*Real.log (f (Fin.cons x z))),
    weightedMean_product π (productWeight π k) (fun x z=>f (Fin.cons x z))]

theorem weightedVariance_pi_succ {X : Type*} [Fintype X] (π : X→ℝ) (k : ℕ)
    (f : (Fin (k+1)→X)→ℝ) :
    weightedVariance (productWeight π (k+1)) f =
      weightedVariance (fun p:X×(Fin k→X)=>π p.1*productWeight π k p.2)
        (fun p=>f (Fin.cons p.1 p.2)) := by
  unfold weightedVariance
  rw [weightedMean_pi_succ π k f,weightedMean_product π (productWeight π k) (fun x z=>f (Fin.cons x z))]
  rw [weightedMean_pi_succ,weightedMean_product π (productWeight π k)
      (fun x z=>(f (Fin.cons x z)-weightedMean π (fun a=>weightedMean (productWeight π k) (fun z=>f (Fin.cons a z))))^2)]

theorem product_section_succ {X : Type*} [Fintype X] [DecidableEq X] (π : X→ℝ)
    (Hπ : ∑ x,π x=1) (k : ℕ) (f : (Fin (k+1)→X)→ℝ) (S : (X→ℝ)→ℝ) :
    weightedMean (productWeight π (k+1)) (fun z=>∑ b,S (fun w=>f (Function.update z b w))) =
      weightedMean (productWeight π k) (fun z=>S (fun w=>f (Fin.cons w z))) +
      weightedMean π (fun x=>weightedMean (productWeight π k)
        (fun z=>∑ b,S (fun w=>f (Fin.cons x (Function.update z b w))))) := by
  rw [weightedMean_pi_succ]
  simp_rw [Fin.sum_univ_succ,Fin.update_cons_zero,←Fin.cons_update]
  let H (z : Fin k→X) := S (fun w=>f (Fin.cons w z))
  let T (x : X) (z : Fin k→X) := ∑ b,S (fun w=>f (Fin.cons x (Function.update z b w)))
  change weightedMean π (fun x=>weightedMean (productWeight π k) (fun z=>H z+T x z)) = _
  have L (x : X) : weightedMean (productWeight π k) (fun z=>H z+T x z)=
      weightedMean (productWeight π k) H+weightedMean (productWeight π k) (T x) := by
    unfold weightedMean; simp_rw [mul_add,Finset.sum_add_distrib]
  simp_rw [L]
  unfold weightedMean
  simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,Hπ,one_mul]
  rfl

theorem weightedVariance_pi_tensor {X : Type*} [Fintype X] [DecidableEq X]
    (π : X→ℝ) (hπ : ∀ x,0≤π x) (Hπ : ∑ x,π x=1) (k : ℕ)
    (f : (Fin k→X)→ℝ) :
    weightedVariance (productWeight π k) f ≤
      weightedMean (productWeight π k) (fun z=>∑ b,weightedVariance π (fun w=>f (Function.update z b w))) := by
  induction k with
  | zero => simp [weightedVariance,weightedMean,productWeight]
  | succ k ih =>
    rw [weightedVariance_pi_succ,product_section_succ π Hπ k f (weightedVariance π)]
    have H := weightedVariance_product_bound π (productWeight π k)
      (fun x z=>f (Fin.cons x z)) hπ (productWeight_nonneg π hπ k) Hπ (productWeight_normalized π Hπ k)
    refine H.trans ?_
    rw [add_comm]
    apply add_le_add_left
    exact Finset.sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (ih fun z=>f (Fin.cons x z)) (hπ x)

theorem weightedEntropy_pi_tensor {X : Type*} [Fintype X] [DecidableEq X]
    (π : X→ℝ) (hπ : ∀ x,0≤π x) (Hπ : ∑ x,π x=1) (k : ℕ)
    (f : (Fin k→X)→ℝ) :
    weightedEntropy (productWeight π k) (fun z=>f z^2) ≤
      weightedMean (productWeight π k) (fun z=>∑ b,weightedEntropy π (fun w=>f (Function.update z b w)^2)) := by
  induction k with
  | zero => simp [weightedEntropy,weightedMean,productWeight]
  | succ k ih =>
    rw [weightedEntropy_pi_succ,product_section_succ π Hπ k f (fun g=>weightedEntropy π (fun w=>g w^2))]
    have H := weightedEntropy_product_bound π (productWeight π k)
      (fun x z=>f (Fin.cons x z)^2) hπ (productWeight_nonneg π hπ k) (fun x z=>sq_nonneg _)
    refine H.trans ?_
    rw [add_comm]
    apply add_le_add_left
    exact Finset.sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (ih fun z=>f (Fin.cons x z)) (hπ x)

#print axioms productWeight_normalized
#print axioms weightedVariance_pi_tensor
#print axioms weightedEntropy_pi_tensor
end FA1FLine
