import RKGroundReduction

namespace RKUniform
open Filter
open scoped Topology NNReal

theorem exists_reduced_ground_order (A : Tableau n)
    (ho : classicalOrderAtLeastFivePlane A) :
    ∃ (m : ℕ) (_ : m ≤ n) (C : Tableau m),
      ReducedKeys C ∧ (∀ i, C.c i = 0 → C.a i ≠ 0) ∧ orderFiveZeroStartPlane C ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (t h : ℝ) (u : E) (f : ℝ → E → E), f t u = 0 →
          step C t h u f = step A t h u f) := by
  obtain ⟨m,hm,C,hkeys,ha,hstep⟩ := reduction_with_zero_sample A
  refine ⟨m,hm,C,?_,ha,?_,hstep⟩
  · intro i j hij hc ha
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact hkeys i j hl hc ha
    · exact hkeys j i hl hc.symm ha.symm
  · intro f u t hf hzero hu
    obtain ⟨K,ε,hK,hε,h⟩ := ho f u t hf hu
    refine ⟨K,ε,hK,hε,?_⟩
    intro h0 hp hl
    rw [hstep Plane5 t h0 (u t) (fun s x => f (s,x)) hzero]
    exact h h0 hp hl

end RKUniform
