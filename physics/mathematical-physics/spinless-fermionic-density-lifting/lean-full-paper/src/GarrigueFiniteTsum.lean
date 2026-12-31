import GarrigueHilbertColumnMap

noncomputable section
open scoped BigOperators
namespace GarrigueFull
variable {ι J:Type*}
theorem finite_tsum_sum (f:J→ι→ℝ) (h:∀ j,Summable (f j)) (s:Finset J) :
    Summable (fun i=>∑ j∈s,f j i) ∧
      (∑' i,∑ j∈s,f j i)=∑ j∈s,∑' i,f j i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,tsum_zero]
    exact ⟨summable_zero,True.intro⟩
  | @insert j s hj hs =>
    constructor
    · simpa only [Finset.sum_insert hj] using (h j).add hs.1
    · simp only [Finset.sum_insert hj]
      rw [(h j).tsum_add hs.1,hs.2]

#print axioms finite_tsum_sum
end GarrigueFull
