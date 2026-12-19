import TowerProduct
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Topology.MetricSpace.Pseudo.Defs

noncomputable section
open Function
open scoped MatrixGroups
namespace OrbifoldResidual

abbrev PS (p : ℕ) := PSL(2,ZMod (p+1))
def Deck : List ℕ → Type
  | [] => PUnit
  | p::s => Deck s × PS p
instance deckGroup (s : List ℕ) : Group (Deck s) := by
  induction s with
  | nil => change Group PUnit; infer_instance
  | cons p s h => change Group (Deck s × PS p); infer_instance
instance deckFinite (s : List ℕ) : Finite (Deck s) := by
  induction s with
  | nil => change Finite PUnit; infer_instance
  | cons p s h => change Finite (Deck s × PS p); infer_instance

variable {G C X : Type*} [Group G] [Group C] [PseudoMetricSpace X] [MulAction G X]

def avoidsDisplacement (N : Subgroup G) (D : ℝ) : Prop :=
  ∀ g ∈ N, g≠1 → ∀ x : X, D<dist x (g • x)

structure GoodPrime (χ : G→*C) (D : ℝ) (p : ℕ) where
  isPrime : Nat.Prime (p+1)
  simple : IsSimpleGroup (PS p)
  map : G→*PS p
  positiveOnto : Surjective (map.comp χ.ker.subtype)
  avoid : avoidsDisplacement (X:=X) map.ker D

structure Stage (χ : G→*C) (n : ℕ) where
  primes : List ℕ
  length_exact : primes.length=n
  map : G→*Deck primes
  ontoPositive : Surjective (map.comp χ.ker.subtype)
  avoid : 0<n → avoidsDisplacement (X:=X) map.ker (n:ℝ)
  nodup : primes.Nodup

def stageZero (χ : G→*C) : Stage (X:=X) χ 0 where
  primes := []
  length_exact := rfl
  map := 1
  ontoPositive x := by change PUnit at x; cases x; exact ⟨1,rfl⟩
  avoid h := (Nat.lt_irrefl _ h).elim
  nodup := List.nodup_nil

end OrbifoldResidual
