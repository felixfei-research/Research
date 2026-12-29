import ASEPActualDegreeOneBulkCyclePair
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeOneStripL (j:ℕ):Site:=(j,-1)
def actualDegreeOneStripM (j:ℕ):Site:=(j,0)
def actualDegreeOneStripH (j:ℕ):Site:=(j,1)

def actualDegreeOneStripRaw (E:Site→Site→ℂ) (j:ℕ):ℂ:=
  E (actualDegreeOneStripL (j+1)) (actualDegreeOneStripM j)-
  E (actualDegreeOneStripL (j+1)) (actualDegreeOneStripM (j+1))+
  E (actualDegreeOneStripM j) (actualDegreeOneStripH (j+1))-
  E (actualDegreeOneStripM j) (actualDegreeOneStripH j)

def actualDegreeOneStripLowerCycle (E:Site→Site→ℂ) (j:ℕ):ℂ:=
  E (actualDegreeOneStripL (j+1)) (actualDegreeOneStripM j)+
  E (actualDegreeOneStripM j) (actualDegreeOneStripM (j+1))+
  E (actualDegreeOneStripM (j+1)) (actualDegreeOneStripL (j+1))

def actualDegreeOneStripUpperCycle (E:Site→Site→ℂ) (j:ℕ):ℂ:=
  E (actualDegreeOneStripM j) (actualDegreeOneStripH (j+1))+
  E (actualDegreeOneStripH (j+1)) (actualDegreeOneStripH j)+
  E (actualDegreeOneStripH j) (actualDegreeOneStripM j)

def actualDegreeOneStripPlaquette (E:Site→Site→ℂ) (j:ℕ):ℂ:=
  E (actualDegreeOneStripM j) (actualDegreeOneStripM (j+1))+
  E (actualDegreeOneStripM (j+1)) (actualDegreeOneStripH (j+1))+
  E (actualDegreeOneStripH (j+1)) (actualDegreeOneStripH j)+
  E (actualDegreeOneStripH j) (actualDegreeOneStripM j)

def actualDegreeOneStripEndpoint (E:Site→Site→ℂ):ℂ:=
  E (actualDegreeOneStripL 0) (actualDegreeOneStripM 0)+E (actualDegreeOneStripM 0) (actualDegreeOneStripH 0)+E (actualDegreeOneStripH 0) (actualDegreeOneStripL 0)

theorem actualDegreeOneStripFiniteTelescoping (E:Site→Site→ℂ) (hE:∀a b,E b a= -E a b) (N:ℕ):
    (∑j∈Finset.range N,actualDegreeOneStripRaw E j)-E (actualDegreeOneStripL 0) (actualDegreeOneStripM 0)=
      (∑j∈Finset.range N,(actualDegreeOneStripLowerCycle E j+actualDegreeOneStripUpperCycle E j-actualDegreeOneStripPlaquette E j))-
      actualDegreeOneStripEndpoint E-E (actualDegreeOneStripL 0) (actualDegreeOneStripH 0)+
      E (actualDegreeOneStripM N) (actualDegreeOneStripH N):=by
  induction N with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,zero_sub,actualDegreeOneStripEndpoint]
    rw [hE (actualDegreeOneStripL 0) (actualDegreeOneStripH 0)]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have h:actualDegreeOneStripRaw E N=
      actualDegreeOneStripLowerCycle E N+actualDegreeOneStripUpperCycle E N-actualDegreeOneStripPlaquette E N+
      E (actualDegreeOneStripM (N+1)) (actualDegreeOneStripH (N+1))-E (actualDegreeOneStripM N) (actualDegreeOneStripH N):=by
      unfold actualDegreeOneStripRaw actualDegreeOneStripLowerCycle actualDegreeOneStripUpperCycle actualDegreeOneStripPlaquette
      rw [hE (actualDegreeOneStripL (N+1)) (actualDegreeOneStripM (N+1))]
      ring
    rw [h]
    rw [show (∑j∈Finset.range N,actualDegreeOneStripRaw E j)+
      (actualDegreeOneStripLowerCycle E N+actualDegreeOneStripUpperCycle E N-actualDegreeOneStripPlaquette E N+
      E (actualDegreeOneStripM (N+1)) (actualDegreeOneStripH (N+1))-E (actualDegreeOneStripM N) (actualDegreeOneStripH N))-
      E (actualDegreeOneStripL 0) (actualDegreeOneStripM 0)=
      ((∑j∈Finset.range N,actualDegreeOneStripRaw E j)-E (actualDegreeOneStripL 0) (actualDegreeOneStripM 0))+
      (actualDegreeOneStripLowerCycle E N+actualDegreeOneStripUpperCycle E N-actualDegreeOneStripPlaquette E N+
      E (actualDegreeOneStripM (N+1)) (actualDegreeOneStripH (N+1))-E (actualDegreeOneStripM N) (actualDegreeOneStripH N)) by ring,ih]
    ring

theorem actualDegreeOneBulkRaisingStripFinite (f:Site→ℂ) (g:Finset Site→ℂ) (N:ℕ):
    (∑j∈Finset.range N,actualDegreeOneStripRaw (actualDegreeOneBulkEdgeRaising f g) j)-
      actualDegreeOneBulkEdgeRaising f g (actualDegreeOneStripL 0) (actualDegreeOneStripM 0)=
    (∑j∈Finset.range N,
      (actualDegreeOneBulkTriangleRaising f g (actualDegreeOneStripL (j+1)) (actualDegreeOneStripM j) (actualDegreeOneStripM (j+1))+
      actualDegreeOneBulkTriangleRaising f g (actualDegreeOneStripM j) (actualDegreeOneStripH (j+1)) (actualDegreeOneStripH j)-
      actualDegreeOneBulkPlaquetteRaising f g (actualDegreeOneStripM j) (actualDegreeOneStripM (j+1)) (actualDegreeOneStripH (j+1)) (actualDegreeOneStripH j)))-
      actualDegreeOneBulkTriangleRaising f g (actualDegreeOneStripL 0) (actualDegreeOneStripM 0) (actualDegreeOneStripH 0)-
      actualDegreeOneBulkEdgeRaising f g (actualDegreeOneStripL 0) (actualDegreeOneStripH 0)+
      actualDegreeOneBulkEdgeRaising f g (actualDegreeOneStripM N) (actualDegreeOneStripH N):=
  actualDegreeOneStripFiniteTelescoping _ (actualDegreeOneBulkEdgeRaisingReverse f g) N

#print axioms actualDegreeOneStripFiniteTelescoping
#print axioms actualDegreeOneBulkRaisingStripFinite
end
end ASEPTwoPin
