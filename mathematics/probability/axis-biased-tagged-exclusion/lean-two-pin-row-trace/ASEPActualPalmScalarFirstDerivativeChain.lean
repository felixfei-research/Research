import ASEPActualPalmCylinderResolventDenseWithinSmooth
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmScalarDerivativeChain (s:Set ℝ) (hs:UniqueDiffOn ℝ s) (F:ℕ→ℝ→ℝ)
    (h:∀n:ℕ,∀x∈s,HasDerivWithinAt (F n) (F (n+1) x) s x):
    (∀n:ℕ,ContDiffOn ℝ (↑(⊤:ℕ∞)) (F n) s)∧
      (∀n k:ℕ,∀x∈s,iteratedDerivWithin k (F n) s x=F (n+k) x):=by
  have hEq:∀n:ℕ,∀x∈s,derivWithin (F n) s x=F (n+1) x:=
    fun n x hx=>(h n x hx).derivWithin (hs x hx)
  have hc:∀k n:ℕ,ContDiffOn ℝ (k:WithTop ℕ∞) (F n) s:=by
    intro k
    induction k with
    | zero=>
      intro n
      rw [Nat.cast_zero,contDiffOn_zero]
      exact fun x hx=>(h n x hx).continuousWithinAt
    | succ k ih=>
      intro n
      rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin hs]
      refine ⟨fun x hx=>(h n x hx).differentiableWithinAt,?_,?_⟩
      · intro he
        have hne:((k:WithTop ℕ∞))≠⊤:=by exact_mod_cast (show (k:WithTop ℕ∞)≠⊤ from WithTop.coe_ne_top)
        exact (hne he).elim
      · exact (ih (n+1)).congr (hEq n)
  refine ⟨fun n=>contDiffOn_infty.mpr (fun k=>hc k n),?_⟩
  intro n k
  induction k with
  | zero=>simp [iteratedDerivWithin_zero]
  | succ k ih=>
    intro x hx
    rw [iteratedDerivWithin_succ,derivWithin_congr ih (ih x hx),hEq (n+k) x hx]
    congr 1

#print axioms actualPalmScalarDerivativeChain
end
end ASEPTwoPin
