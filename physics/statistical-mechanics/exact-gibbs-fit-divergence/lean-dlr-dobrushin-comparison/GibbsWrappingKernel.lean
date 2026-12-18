import GibbsWrap
open scoped BigOperators
open Function Set
namespace GibbsFit.Binary
variable {k n : ℕ}
local notation "N" => n+k+1
noncomputable def infiniteFinitePairKernel (a : Fin (k+1)→ℝ) (z : ℤ) (x : Configuration) : ℝ :=
  logistic (∑ r, 2*a r*(GibbsFlip.spin (x (z+r.val)) + GibbsFlip.spin (x (z-r.val))))
theorem fincast_bondOffset_eq {r : Fin (k+1)} : castOffset N (r.val:ℤ) = bondOffset r := by
  rw [castOffset_nat]
  apply Fin.ext
  change r.val%N = r.val
  exact Nat.mod_eq_of_lt (by have h := r.isLt; omega)
theorem actual_infiniteFinitePairKernel_on_periodic (a : Fin (k+1)→ℝ) (ha : a 0=0)
    (z : ℤ) (i : Fin N) (x : Word (Fin N)) :
    plusKernel (thermalWeight (finitePairPotential a) n) (i+castOffset N z) x =
      infiniteFinitePairKernel a z (cyclicEmbedding x i) := by
  rw [actual_finitePair_logistic a ha]
  unfold infiniteFinitePairKernel
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  simp only [cyclicEmbedding_eval_castOffset,castOffset_sub]
  have hplus : castOffset N (z+r.val) = castOffset N z + castOffset N (r.val:ℤ) := by
    unfold castOffset
    rw [Int.cast_add,map_add]
  rw [hplus, fincast_bondOffset_eq]
  congr 3 <;> abel
#print axioms actual_infiniteFinitePairKernel_on_periodic
end GibbsFit.Binary

