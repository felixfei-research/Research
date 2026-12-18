import EndoPairIndex
import Mathlib.Logic.Equiv.Fin.Basic
noncomputable section
namespace EndoJordan
open Set

def pairPlacement (q : ℕ) : PairId q × Fin 2 ≃ RoomId q :=
  (Equiv.sigmaProdDistrib _ _).trans
    (Equiv.sigmaCongrRight fun n =>
      (((finCongr (pow_two (rows q n))).trans finProdFinEquiv.symm).prodCongr
        (Equiv.refl (Fin 2))).trans
      ((Equiv.prodAssoc _ _ _).trans
        ((Equiv.refl _).prodCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))))))

theorem pairPlacement_coords (q : ℕ) (p : PairId q) (a : Fin 2) :
    let u := ((finCongr (pow_two (rows q p.1))).trans finProdFinEquiv.symm) p.2
    (pairPlacement q (p,a)).1 = p.1 ∧
    (pairPlacement q (p,a)).2.1.val = u.1.val ∧
    (pairPlacement q (p,a)).2.2.val = 2*u.2.val+a.val := by
  refine ⟨rfl,rfl,?_⟩
  exact Nat.add_comm _ _

#print axioms pairPlacement_coords
end EndoJordan
