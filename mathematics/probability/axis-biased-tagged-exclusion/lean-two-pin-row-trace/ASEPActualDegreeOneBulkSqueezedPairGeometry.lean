import ASEPActualDegreeOneBulkStripFiniteDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeOneSqueezedEdge (E:Site→Site→ℂ) (v a:Site):ℂ:=
  if unSqueezeSite a= -v then 0 else E a (squeezeSite (unSqueezeSite a+v))

theorem actualDegreeOneSqueezedEast (E:Site→Site→ℂ) (x y:ℤ):
    actualDegreeOneSqueezedEdge E (1,0) (x,y)=
      if y=0∧x= -1 then 0 else E (x,y) (x+1,y):=by
  unfold actualDegreeOneSqueezedEdge unSqueezeSite squeezeSite
  by_cases hy:y=0
  · subst y
    by_cases hx:0≤x
    · have h:0<x+1+1:=by omega
      simp [hx,h,show x≠ -1 by omega,show x+1≠ -1 by omega]
    · by_cases hm:x= -1
      · subst x;norm_num
      · have h:¬0<x+1:=by omega
        simp [hx,hm,h,show x≠ -1 by omega]
  · simp [hy]

theorem actualDegreeOneSqueezedNorth (E:Site→Site→ℂ) (x y:ℤ):
    actualDegreeOneSqueezedEdge E (0,1) (x,y)=
      if y= -1∧x=0 then 0 else if y= -1∧0<x then E (x,y) (x-1,0)
      else if y=0∧0≤x then E (x,y) (x+1,1) else E (x,y) (x,y+1):=by
  unfold actualDegreeOneSqueezedEdge unSqueezeSite squeezeSite
  by_cases hy:y=0
  · subst y
    by_cases hx:0≤x <;> simp [hx]
  · by_cases hm:y= -1
    · subst y
      by_cases hz:x=0
      · subst x;norm_num
      · by_cases hp:0<x <;> simp [hz,hp]
    · have h: y+1≠0:=by omega
      simp [hy,hm,h]

theorem actualDegreeOnePhysicalEdgePair (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (v:Site) (hv:v≠0)
    (u:JointOrbitSeq) (g:Finset Site→ℂ) (a:Site):
    let x:=unSqueezeSite a
    let b:=squeezeSite (x+v)
    star (g {a,b})*actualPalmBulkSiteOperator ρ v x (actualDegreeOneCloudCoeff u) {a,b}=
    -(Real.sqrt (ρ*(1-ρ)):ℂ)*actualDegreeOneSqueezedEdge (actualDegreeOneBulkEdgeRaising (fun z=>u (actualPalmSiteIndex z)) g) v a:=by
  intro x b
  by_cases hx:x= -v
  · unfold actualPalmBulkSiteOperator actualDegreeOneSqueezedEdge
    simp [x,hx]
  · have hn:x≠0:=unSqueezeSite_nonzero a
    have hnext:x+v≠0:=by intro h;apply hx;exact eq_neg_of_add_eq_zero_left h
    have hab:a≠b:=by
      intro h
      have hh:=congrArg unSqueezeSite h
      change x=unSqueezeSite (squeezeSite (x+v)) at hh
      rw [unSqueeze_squeeze _ hnext] at hh
      exact hv (add_left_cancel (show x+v=x+0 by simpa using hh.symm))
    have hp:actualPalmBulkSiteOperator ρ v x (actualDegreeOneCloudCoeff u)=actualBulkDirectedMarkOperator ρ a b (actualDegreeOneCloudCoeff u):=by
      unfold actualPalmBulkSiteOperator
      rw [if_neg (by tauto),show squeezeSite x=a from squeeze_unSqueeze a]
    rw [hp,(actualDegreeOneBulkDirectedEndpoints ρ hρ hρ1 a b hab u).2.2.2]
    unfold actualDegreeOneSqueezedEdge
    rw [if_neg hx]
    unfold actualDegreeOneBulkEdgeRaising
    ring

#print axioms actualDegreeOneSqueezedEast
#print axioms actualDegreeOneSqueezedNorth
#print axioms actualDegreeOnePhysicalEdgePair
end
end ASEPTwoPin
