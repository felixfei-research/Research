import CDBipComplexEncoder
import CDBipGroup

open scoped BigOperators
noncomputable section
namespace CDBipartite

def cutBit (k : Fin 5) (j : Fin 4) : Bool := decide (j.val < k.val)

def entryCoeff (k l : Fin 5) : C25 :=
  formVecC (qubitAffine (cutBit k 0) (cutBit l 0)) (qubitAffine (cutBit k 1) (cutBit l 1))
    (qubitAffine (cutBit k 2) (cutBit l 2)) (qubitAffine (cutBit k 3) (cutBit l 3))

theorem select_four (k : Fin 5) (u v : ℂ) :
    ((if cutBit k 0 then v else u) * (if cutBit k 1 then v else u) *
      (if cutBit k 2 then v else u) * (if cutBit k 3 then v else u)) =
      binomialPower u v k.val := by
  fin_cases k <;> norm_num [cutBit,binomialPower,Fin.val_succ] <;> ring

theorem entryCoeff_eval (x y z : ℝ) (h : SphereQuartic x y z) (k l : Fin 5) :
    pairC (entryCoeff k l) (feat x y z) =
      binomialPower (spinA z) (spinB x y z) k.val *
        star (binomialPower (spinA z) (spinB x y z) l.val) := by
  rw [entryCoeff,formPairC _ _ _ _ x y z h]
  simp_rw [qubitAffine_eval _ _ x y z h]
  let u := spinA z
  let v := spinB x y z
  have hk := select_four k u v
  have hl := congrArg (star : ℂ→ℂ) (select_four l u v)
  simp only [star_mul] at hl
  simp only [spinor]
  rw [←hk,←hl]
  ring

def massMatrix (m : V25) : Matrix (Fin 5) (Fin 5) ℂ := fun k l=>pairC (entryCoeff k l) m

def physMatrix {r s : ℕ} (h : r+s=4) (m : V25) :
    Matrix (Fin (r+1) × Fin (s+1)) (Fin (r+1) × Fin (s+1)) ℂ :=
  fun i j => (weight r i.1:ℂ)*(weight s i.2:ℂ)*(weight r j.1:ℂ)*(weight s j.2:ℂ)*
    massMatrix m (count h i.1 i.2) (count h j.1 j.2)

theorem pure_eval (r s : ℕ) (h : r+s=4) (x y z : ℝ) (hs : SphereQuartic x y z) :
    ∀ i j, physMatrix h (feat x y z) i j =
      outer (fun i : Fin (r+1)×Fin (s+1) =>
        symVec r (spinA z) (spinB x y z) i.1 * symVec s (spinA z) (spinB x y z) i.2) i j := by
  intro i j
  rcases i with ⟨i,i'⟩
  rcases j with ⟨j,j'⟩
  unfold physMatrix massMatrix
  rw [entryCoeff_eval x y z hs]
  change _ = (symVec r (spinA z) (spinB x y z) i * symVec s (spinA z) (spinB x y z) i') *
    star (symVec r (spinA z) (spinB x y z) j * symVec s (spinA z) (spinB x y z) j')
  rw [words_split _ _ h,words_split _ _ h]
  simp only [Wvec,star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

#print axioms entryCoeff_eval
#print axioms pure_eval
end CDBipartite
