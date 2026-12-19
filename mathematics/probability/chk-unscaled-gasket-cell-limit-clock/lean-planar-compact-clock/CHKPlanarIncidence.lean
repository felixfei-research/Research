import CHKPlanarAdjacency
import Mathlib.Data.Set.Basic
open Set
namespace CHKClock
abbrev WedgeVertex := ℕ×ℕ
structure WedgeFace where
  x : ℕ
  y : ℕ
  down : Bool
  deriving DecidableEq

def wedgeFaceVertices (f : WedgeFace) : Set WedgeVertex :=
  if f.down then {((f.x+1,f.y)),((f.x,f.y+1)),((f.x+1,f.y+1))}
  else {(f.x,f.y),(f.x+1,f.y),(f.x,f.y+1)}

def faceIncidence (u v : WedgeVertex) : Set WedgeFace :=
  {f | u∈wedgeFaceVertices f ∧ v∈wedgeFaceVertices f}

theorem horizontal_incidence (x y : ℕ) :
    faceIncidence (x,y) (x+1,y) =
      insert ⟨x,y,false⟩ (if y=0 then ∅ else {⟨x,y-1,true⟩}) := by
  ext f
  rcases f with ⟨p,q,d⟩
  cases d <;> by_cases hy : y=0 <;>
    simp [faceIncidence,wedgeFaceVertices,hy,WedgeFace.mk.injEq,Prod.mk.injEq] <;> omega

theorem vertical_incidence (x y : ℕ) :
    faceIncidence (x,y) (x,y+1) =
      insert ⟨x,y,false⟩ (if x=0 then ∅ else {⟨x-1,y,true⟩}) := by
  ext f
  rcases f with ⟨p,q,d⟩
  cases d <;> by_cases hx : x=0 <;>
    simp [faceIncidence,wedgeFaceVertices,hx,WedgeFace.mk.injEq,Prod.mk.injEq] <;> omega

theorem diagonal_incidence (x y : ℕ) :
    faceIncidence (x+1,y) (x,y+1) =
      {⟨x,y,false⟩,⟨x,y,true⟩} := by
  ext f
  rcases f with ⟨p,q,d⟩
  cases d <;>
    simp [faceIncidence,wedgeFaceVertices,WedgeFace.mk.injEq,Prod.mk.injEq] <;> omega
end CHKClock
