import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SylvesterGrid
abbrev IPoint := Int × Int
abbrev Tile := Fin 64

def orient (x y z : IPoint) : Int :=
  (y.1-x.1)*(z.2-x.2) - (y.2-x.2)*(z.1-x.1)

def corner (i : Tile) (s t : Bool) : IPoint :=
  (100*(i.val%8 : Nat) + if s then 100 else 0,
   8 + 99*(i.val/8 : Nat) + if t then 99 else 0)

def corners (i : Tile) : List IPoint :=
  [corner i false false, corner i false true, corner i true false, corner i true true]

def positive (a b c : List IPoint) : Bool :=
  a.all fun x => b.all fun y => c.all fun z => decide (0 < orient x y z)

def pairDirect (i j : Tile) : Bool :=
  positive [(0,0)] (corners i) (corners j) &&
  positive [(8,0)] (corners i) (corners j)

def pairCache : Array (Array Bool) :=
  Array.ofFn (fun i : Tile => Array.ofFn (pairDirect i))

def pair (i j : Tile) : Bool :=
  (pairCache[i.val]?.getD #[])[j.val]?.getD false

def good (i j k : Tile) : Bool :=
  pair i j && pair i k && pair j k && positive (corners i) (corners j) (corners k)

def row (i : Tile) : Nat :=
  (List.ofFn fun j : Tile =>
    (List.ofFn fun k : Tile => if good i j k then (1:Nat) else 0).sum).sum



theorem pair_eq (i j : Tile) : pair i j = pairDirect i j := by
  simp [pair, pairCache, i.isLt,j.isLt]

theorem corner_mem (i : Tile) (s t : Bool) : corner i s t ∈ corners i := by
  cases s <;> cases t <;> simp [corners]

end SylvesterGrid
