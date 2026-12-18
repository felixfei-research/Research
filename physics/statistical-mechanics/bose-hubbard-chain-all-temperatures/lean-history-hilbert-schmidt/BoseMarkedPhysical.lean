import BoseMarkedDyson
import BoseShuffleOrder

open scoped BigOperators Matrix Matrix.Norms.Operator
open Set MeasureTheory NormedSpace
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1300000

def pairDiagonalGenerator (Q R : ℕ) (β U μ : ℝ) : Mat (PairConfig Q R) :=
  Matrix.diagonal (fun p => -β *(site U μ p.1.val + site U μ p.2.val))

theorem factor_eq_matexp (Q R : ℕ) (β U μ t : ℝ) :
    pairedFactor Q R β U μ t = matExp (pairDiagonalGenerator Q R β U μ) t := by
  unfold matExp pairDiagonalGenerator pairedFactor
  rw [← Matrix.diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext p
  rw [Pi.coe_exp]
  simp only [Pi.smul_apply, smul_eq_mul, Real.exp_eq_exp_ℝ]
  congr 1
  ring

def abstractEventsWord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Mat ι) (B : Bool → Mat ι) (T : ℝ) (t : ℝ) :
    List Event → Mat ι
  | [] => matExp A (T-t)
  | e::es => abstractEventsWord A B T e.time es * B e.up * matExp A (e.time-t)

theorem abstractEventsWord_append {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Mat ι) (B : Bool → Mat ι) (T t : ℝ) (l : List Event) (e : Event) :
    abstractEventsWord A B T t (l++[e]) =
      matExp A (T-e.time) * B e.up * abstractEventsWord A B e.time t l := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    simp only [List.cons_append,abstractEventsWord,ih]
    simp only [mul_assoc]

theorem pairWord_abstract (Q R : ℕ) (β U μ J t : ℝ) (l : List Event) :
    pairWord Q R β U μ J t l =
      abstractEventsWord (pairDiagonalGenerator Q R β U μ)
        (fun b => (β*J) • pairedLadder Q R b) 1 t l := by
  induction l generalizing t with
  | nil => exact factor_eq_matexp ..
  | cons e l ih => simp only [pairWord,abstractEventsWord,ih,factor_eq_matexp]

theorem abstractEventsWord_ordered {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Mat ι) (B : Bool → Mat ι) (n : ℕ) (T : ℝ) (ev : Fin n → Event) :
    abstractEventsWord A B T 0 (List.ofFn ev) =
      markedTimeWord A B n T (fun i => (ev i).time) (fun i => (ev i).up) := by
  induction n generalizing T with
  | zero => simp [markedTimeWord,abstractEventsWord]
  | succ n ih =>
    rw [List.ofFn_succ_last, abstractEventsWord_append,markedTimeWord,ih]
    rfl

end BoseTransfer
