import BoseTraceJensen
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped BigOperators Matrix Kronecker
noncomputable section
namespace BoseTransfer

abbrev SiteConfig (Q : ℕ) := Fin (Q+1)

def create (Q : ℕ) : Matrix (SiteConfig Q) (SiteConfig Q) ℝ :=
  fun i j => if i.val=j.val+1 then Real.sqrt (i.val:ℝ) else 0
def annihilate (Q : ℕ) : Matrix (SiteConfig Q) (SiteConfig Q) ℝ := (create Q)ᵀ

def factor (Q : ℕ) (β U μ time : ℝ) : Matrix (SiteConfig Q) (SiteConfig Q) ℝ :=
  Matrix.diagonal fun i => Real.exp (-β*time*site U μ i.val)

def ladder (Q : ℕ) (up : Bool) : Matrix (SiteConfig Q) (SiteConfig Q) ℝ :=
  if up then create Q else annihilate Q

def pairedLadder (Q₁ Q₂ : ℕ) (up : Bool) :
    Matrix (PairConfig Q₁ Q₂) (PairConfig Q₁ Q₂) ℝ :=
  if up then create Q₁ ⊗ₖ create Q₂ else annihilate Q₁ ⊗ₖ annihilate Q₂

def pairedFactor (Q₁ Q₂ : ℕ) (β U μ time : ℝ) :
    Matrix (PairConfig Q₁ Q₂) (PairConfig Q₁ Q₂) ℝ :=
  Matrix.diagonal fun p => Real.exp (-β*time*(site U μ p.1.val+site U μ p.2.val))

theorem pair_factors (Q₁ Q₂ : ℕ) (β U μ time : ℝ) :
    factor Q₁ β U μ time ⊗ₖ factor Q₂ β U μ time = pairedFactor Q₁ Q₂ β U μ time := by
  unfold factor pairedFactor
  rw [Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext p
  rw [← Real.exp_add]
  congr 1
  ring

theorem pair_ladders (Q₁ Q₂ : ℕ) (up : Bool) :
    ladder Q₁ up ⊗ₖ ladder Q₂ up = pairedLadder Q₁ Q₂ up := by cases up <;> rfl

structure Event where
  time : ℝ
  left : Bool
  plus : Bool
deriving DecidableEq

def Event.up (e : Event) : Bool := e.left == e.plus

def ordered (events : List Event) : Prop :=
  events.Pairwise (fun a b => a.time < b.time) ∧ ∀ e ∈ events, 0 < e.time ∧ e.time < 1

def word (Q : ℕ) (β U μ J : ℝ) (t : ℝ) :
    List Event → Matrix (SiteConfig Q) (SiteConfig Q) ℝ
  | [] => factor Q β U μ (1-t)
  | e::events => word Q β U μ J e.time events *
      (Real.sqrt (β*J) • ladder Q e.up) * factor Q β U μ (e.time-t)

def pairWord (Q₁ Q₂ : ℕ) (β U μ J : ℝ) (t : ℝ) :
    List Event → Matrix (PairConfig Q₁ Q₂) (PairConfig Q₁ Q₂) ℝ
  | [] => pairedFactor Q₁ Q₂ β U μ (1-t)
  | e::events => pairWord Q₁ Q₂ β U μ J e.time events *
      ((β*J) • pairedLadder Q₁ Q₂ e.up) * pairedFactor Q₁ Q₂ β U μ (e.time-t)

def pathKernel (Q : ℕ) (β U μ J : ℝ) (es : List Event) : ℝ :=
  (word Q β U μ J 0 es).trace

theorem exact_mixed_word_double (Q₁ Q₂ : ℕ) (β U μ J : ℝ) (hβJ : 0 ≤ β*J)
    (t : ℝ) (events : List Event) :
    word Q₁ β U μ J t events ⊗ₖ word Q₂ β U μ J t events =
      pairWord Q₁ Q₂ β U μ J t events := by
  induction events generalizing t with
  | nil => exact pair_factors Q₁ Q₂ β U μ _
  | cons e events ih =>
    simp only [word,pairWord]
    rw [Matrix.mul_kronecker_mul,Matrix.mul_kronecker_mul,ih,
      pair_factors,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,
      ← pow_two,Real.sq_sqrt hβJ,pair_ladders]

theorem exact_mixed_trace_double (Q₁ Q₂ : ℕ) (β U μ J : ℝ) (hβJ : 0 ≤ β*J)
    (events : List Event) :
    pathKernel Q₁ β U μ J events * pathKernel Q₂ β U μ J events =
      (pairWord Q₁ Q₂ β U μ J 0 events).trace := by
  rw [pathKernel,pathKernel, ← Matrix.trace_kronecker, exact_mixed_word_double _ _ _ _ _ _ hβJ]

end BoseTransfer
