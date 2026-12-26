import LondonActualPhysicalDipoleMain
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace LondonLower
noncomputable section
open scoped BigOperators
open Module Set
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {I K:Type*} [Fintype I] [Fintype K]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def londonHilbertSq (w:I→ℝ)(p:I→H):ℝ:=∑i,w i*‖p i‖^2

def londonHilbertTensorPair (T:I→I→ℝ)(p q:I→H):ℝ:=
  ∑i,∑j,T i j*inner ℝ (p i) (q j)

lemma actual_london_hilbert_parseval (b:OrthonormalBasis K ℝ H)(w:I→ℝ)(p:I→H):
    (∑k,weightedSq w (fun i=>inner ℝ (b k) (p i)))=londonHilbertSq w p:=by
  unfold weightedSq londonHilbertSq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.mul_sum,b.sum_sq_inner_right]

lemma actual_london_hilbert_pair_expand (b:OrthonormalBasis K ℝ H)(T:I→I→ℝ)(p q:I→H):
    londonHilbertTensorPair T p q=∑k,tensorPair T (fun i=>inner ℝ (b k) (p i))
      (fun j=>inner ℝ (b k) (q j)):=by
  let f:=fun i j k=>inner ℝ (b k) (p i)*T i j*inner ℝ (b k) (q j)
  have H1:(∑i,∑j,T i j*inner ℝ (p i) (q j))=∑i,∑j,∑k,f i j k:=by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [←b.sum_inner_mul_inner (p i) (q j),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold f
    rw [real_inner_comm (p i) (b k)]
    ring
  have H2:(∑i,∑j,∑k,f i j k)=∑i,∑k,∑j,f i j k:=by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  unfold londonHilbertTensorPair tensorPair
  rw [H1,H2,Finset.sum_comm]

/-- Scalar weighted bilinear estimate extends to any genuine finite
orthonormal coordinate system without a dimension factor. -/
theorem actual_london_hilbert_basis_bound (b:OrthonormalBasis K ℝ H)
    (w:I→ℝ)(T:I→I→ℝ){C:ℝ}(hw:∀i,0≤w i)(hC:0≤C)
    (hB:∀p q:I→ℝ,|tensorPair T p q|≤C*Real.sqrt (weightedSq w p)*Real.sqrt (weightedSq w q))
    (p q:I→H):
    |londonHilbertTensorPair T p q|≤C*Real.sqrt (londonHilbertSq w p)*Real.sqrt (londonHilbertSq w q):=by
  let a:=fun k=>weightedSq w (fun i=>inner ℝ (b k) (p i))
  let d:=fun k=>weightedSq w (fun i=>inner ℝ (b k) (q i))
  have ha(k:K):0≤a k:=actual_weighted_sq_nonneg w _ hw
  have hd(k:K):0≤d k:=actual_weighted_sq_nonneg w _ hw
  have hS:(∑k,Real.sqrt (a k)*Real.sqrt (d k))≤
      Real.sqrt (∑k,a k)*Real.sqrt (∑k,d k):=by
    have H:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k=>Real.sqrt (a k)) (fun k=>Real.sqrt (d k))
    simp only [Real.sq_sqrt (ha _),Real.sq_sqrt (hd _)] at H
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun k _=>ha k)),
      Real.sq_sqrt (Finset.sum_nonneg (fun k _=>hd k))]
    exact H
  rw [actual_london_hilbert_pair_expand b T p q]
  calc
    _≤∑k,|tensorPair T (fun i=>inner ℝ (b k) (p i)) (fun j=>inner ℝ (b k) (q j))|:=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑k,C*(Real.sqrt (a k)*Real.sqrt (d k)):=by
      apply Finset.sum_le_sum
      intro k _
      simpa [a,d,mul_assoc] using hB (fun i=>inner ℝ (b k) (p i)) (fun j=>inner ℝ (b k) (q j))
    _≤C*Real.sqrt (londonHilbertSq w p)*Real.sqrt (londonHilbertSq w q):=by
      rw [←Finset.mul_sum]
      have H:=mul_le_mul_of_nonneg_left hS hC
      unfold a d at H
      rw [actual_london_hilbert_parseval,actual_london_hilbert_parseval] at H
      simpa [mul_assoc] using H

/-- For arbitrary real Hilbert coordinates only the span of the
finitely many input vectors is needed. No finite ambient dimension
or coordinate truncation assumption. -/
theorem actual_london_hilbert_tensor_bound
    (w:I→ℝ)(T:I→I→ℝ){C:ℝ}(hw:∀i,0≤w i)(hC:0≤C)
    (hB:∀p q:I→ℝ,|tensorPair T p q|≤C*Real.sqrt (weightedSq w p)*Real.sqrt (weightedSq w q))
    (p q:I→H):
    |londonHilbertTensorPair T p q|≤C*Real.sqrt (londonHilbertSq w p)*Real.sqrt (londonHilbertSq w q):=by
  let U:=Submodule.span ℝ (Set.range p∪Set.range q)
  letI:FiniteDimensional ℝ U:=FiniteDimensional.span_of_finite ℝ ((Set.finite_range p).union (Set.finite_range q))
  let P:I→U:=fun i=>⟨p i,Submodule.subset_span (Or.inl ⟨i,rfl⟩)⟩
  let Q:I→U:=fun i=>⟨q i,Submodule.subset_span (Or.inr ⟨i,rfl⟩)⟩
  let b:=stdOrthonormalBasis ℝ U
  have H:=actual_london_hilbert_basis_bound b w T hw hC hB P Q
  exact H

#print axioms actual_london_hilbert_parseval
#print axioms actual_london_hilbert_pair_expand
#print axioms actual_london_hilbert_basis_bound
#print axioms actual_london_hilbert_tensor_bound
end
end LondonLower
