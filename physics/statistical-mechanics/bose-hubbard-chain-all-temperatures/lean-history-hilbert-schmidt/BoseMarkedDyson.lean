import BoseDysonSum

open scoped BigOperators Matrix Matrix.Norms.Operator
open Set MeasureTheory
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def markedTimeWord (A : Mat ι) (B : Bool → Mat ι) :
    (n : ℕ) → ℝ → Times n → (Fin n → Bool) → Mat ι
  | 0,T,_,_ => matExp A T
  | n+1,T,x,d =>
    matExp A (T-x (Fin.last n)) * B (d (Fin.last n)) *
      markedTimeWord A B n (x (Fin.last n)) (Fin.init x) (Fin.init d)

theorem markedDyson_sum (A : Mat ι) (B : Bool → Mat ι) (n : ℕ) (T : ℝ) (x : Times n) :
    ∑ d : Fin n → Bool, markedTimeWord A B n T x d =
      timeWord A (B true+B false) n T x := by
  classical
  induction n generalizing T with
  | zero =>
    have : Unique (Fin 0 → Bool) := Pi.uniqueOfIsEmpty _
    simp [markedTimeWord,timeWord]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Bool) (Fin.last n)).toEquiv
    rw [← (Equiv.sum_comp e.symm (markedTimeWord A B (n+1) T x)), Fintype.sum_prod_type]
    have E (b : Bool) (d : Fin n → Bool) :
        markedTimeWord A B (n+1) T x (e.symm (b,d)) =
          matExp A (T-x (Fin.last n)) * B b *
            markedTimeWord A B n (x (Fin.last n)) (Fin.init x) d := by
      rw [markedTimeWord]
      have hh := e.apply_symm_apply (b,d)
      have h1 : e.symm (b,d) (Fin.last n) = b := congrArg Prod.fst hh
      have h2 : Fin.init (e.symm (b,d)) = d := by
        funext i
        have h3 := congrFun (congrArg Prod.snd hh) i
        change e.symm (b,d) ((Fin.last n).succAbove i) = d i at h3
        simpa only [Fin.succAbove_last] using h3
      rw [h1,h2]
    simp_rw [E,←Finset.mul_sum,ih]
    rw [Fintype.sum_bool,timeWord, mul_add,add_mul]

end BoseTransfer
