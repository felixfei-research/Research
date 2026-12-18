import SylvesterWitnessBase
import Mathlib.Tactic

open SylvesterGrid
namespace Sylvester

def minCorner (x y : IPoint) (k : Tile) : IPoint :=
  corner k (decide (x.2 < y.2)) (decide (y.1 < x.1))

theorem minCorner_le (x y : IPoint) (k : Tile) (s t : Bool) :
    SylvesterGrid.orient x y (minCorner x y k) ≤
      SylvesterGrid.orient x y (corner k s t) := by
  have hx : 0 ≤ (100:ℤ) := by decide
  have hy : 0 ≤ (99:ℤ) := by decide
  by_cases h₁ : x.2 < y.2 <;> by_cases h₂ : y.1 < x.1 <;>
    cases s <;> cases t <;>
    simp [minCorner,h₁,h₂,SylvesterGrid.orient,corner] <;>
    nlinarith

def fastPositive (a b : List IPoint) (k : Tile) : Bool :=
  a.all fun x => b.all fun y => decide (0 < SylvesterGrid.orient x y (minCorner x y k))

theorem fastPositive_eq (a b : List IPoint) (k : Tile) :
    fastPositive a b k = positive a b (corners k) := by
  rw [Bool.eq_iff_iff]
  simp only [fastPositive,positive,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h x hx y hy z hz
    unfold corners at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact (h x hx y hy).trans_le (minCorner_le x y k false false)
    · exact (h x hx y hy).trans_le (minCorner_le x y k false true)
    · exact (h x hx y hy).trans_le (minCorner_le x y k true false)
    · exact (h x hx y hy).trans_le (minCorner_le x y k true true)
  · intro h x hx y hy
    exact h x hx y hy _ (corner_mem _ _ _)

def fastPair (i j : Tile) : Bool :=
  fastPositive [(0,0)] (corners i) j && fastPositive [(11,0)] (corners i) j

theorem fastPair_eq (i j : Tile) : fastPair i j = pairDirect i j := by
  simp [fastPair,pairDirect,fastPositive_eq]

def fastValid (i j k : Tile) : Bool :=
  fastPair i j && fastPair i k && fastPair j k && fastPositive (corners i) (corners j) k

theorem fastValid_eq (i j k : Tile) : fastValid i j k = validDirect i j k := by
  simp [fastValid,validDirect,fastPair_eq,fastPositive_eq]

def fastCode (n : Nat) : Bool :=
  decide (n < 121*14641) && fastValid (decode n).1 (decode n).2.1 (decode n).2.2

theorem fastCode_eq (n : Nat) : fastCode n = validCode n := by
  simp [fastCode,validCode,fastValid_eq]

def fastSeen (L : List Nat) : Bool := L.all fastCode

theorem fast_seen_sound (L : List Nat) (h : fastSeen L = true) : seen L = true := by
  simpa [fastSeen,seen,fastCode_eq] using h

#print axioms fast_seen_sound
end Sylvester
