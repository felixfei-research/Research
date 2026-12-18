import LLLSpinUnitary
open scoped BigOperators
namespace LLLCharge
noncomputable section

def finitePair {S : Type*} [Fintype S] (f g : S → ℂ) : ℂ :=
  ∑ i, (starRingEnd ℂ) (f i)*g i

theorem mulVec_finitePair {S : Type*} [Fintype S]
    (W : Matrix S S ℂ) (f g : S → ℂ) :
    finitePair (W.mulVec f) g = finitePair f (W.conjTranspose.mulVec g) := by
  unfold finitePair Matrix.mulVec dotProduct
  simp_rw [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (starRingEnd ℂ) (W j i) * (starRingEnd ℂ) (f i) * g j =
    (starRingEnd ℂ) (f i) * ((starRingEnd ℂ) (W j i)*g j)
  ring

theorem unitary_finitePair {S : Type*} [Fintype S] [DecidableEq S]
    (W : Matrix S S ℂ) (hW : W.conjTranspose*W=1) (f g : S → ℂ) :
    finitePair (W.mulVec f) (W.mulVec g) = finitePair f g := by
  rw [mulVec_finitePair,Matrix.mulVec_mulVec,hW,Matrix.one_mulVec]

theorem finitePair_self {S : Type*} [Fintype S] (f : S → ℂ) :
    finitePair f f = ((∑ i, ‖f i‖^2 : ℝ):ℂ) := by
  unfold finitePair
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm,Complex.mul_conj,Complex.sq_norm]

theorem unitary_squaredNorm {S : Type*} [Fintype S] [DecidableEq S]
    (W : Matrix S S ℂ) (hW : W.conjTranspose*W=1) (f : S → ℂ) :
    (∑ i, ‖W.mulVec f i‖^2) = ∑ i, ‖f i‖^2 := by
  apply Complex.ofReal_injective
  rw [← finitePair_self,← finitePair_self,unitary_finitePair W hW]

#print axioms unitary_finitePair
#print axioms unitary_squaredNorm
end
end LLLCharge
