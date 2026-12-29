import ASEPActualDegreeOneCompletedSingletonOperator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeOneSkewEdge (f g:Site→ℂ) (a b:Site):ℂ:=star (g a)*f b-star (g b)*f a

def actualDegreeOnePairSum (g:Site→ℂ) (B:Finset Site):ℂ:=∑a∈B,g a

theorem actualDegreeOneSkewEdgeReverse (f g:Site→ℂ) (a b:Site):
    actualDegreeOneSkewEdge f g b a= -actualDegreeOneSkewEdge f g a b:=by
  unfold actualDegreeOneSkewEdge;ring

theorem actualDegreeOnePairSumExact (g:Site→ℂ) (a b:Site) (h:a≠b):
    actualDegreeOnePairSum g {a,b}=g a+g b:=by
  unfold actualDegreeOnePairSum
  rw [Finset.sum_insert (by simpa using h),Finset.sum_singleton]

theorem actualDegreeOneSkewEdgePair (f g:Site→ℂ) (a b:Site):
    actualDegreeOneBulkEdgeRaising f (actualDegreeOnePairSum g) a b=
      actualDegreeOneSkewEdge f g a b+star (g b)*f b-star (g a)*f a:=by
  by_cases h:a=b
  · subst b;unfold actualDegreeOneBulkEdgeRaising actualDegreeOneSkewEdge;ring
  · rw [actualDegreeOneBulkEdgeRaising,actualDegreeOnePairSumExact g a b h,star_add]
    unfold actualDegreeOneSkewEdge
    ring

theorem actualDegreeOneSkewTriangle (f g:Site→ℂ) (a b c:Site):
    actualDegreeOneSkewEdge f g a b+actualDegreeOneSkewEdge f g b c+actualDegreeOneSkewEdge f g c a=
      actualDegreeOneBulkTriangleRaising f (actualDegreeOnePairSum g) a b c:=by
  unfold actualDegreeOneBulkTriangleRaising
  simp_rw [actualDegreeOneSkewEdgePair];ring

theorem actualDegreeOneSkewPlaquette (f g:Site→ℂ) (a b c d:Site):
    actualDegreeOneSkewEdge f g a b+actualDegreeOneSkewEdge f g b c+
      actualDegreeOneSkewEdge f g c d+actualDegreeOneSkewEdge f g d a=
      actualDegreeOneBulkPlaquetteRaising f (actualDegreeOnePairSum g) a b c d:=by
  unfold actualDegreeOneBulkPlaquetteRaising
  simp_rw [actualDegreeOneSkewEdgePair];ring

#print axioms actualDegreeOneSkewTriangle
#print axioms actualDegreeOneSkewPlaquette
end
end ASEPTwoPin
