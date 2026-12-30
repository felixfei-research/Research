import ASEP1DActualLabTagWeighted
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def actualLabCylinder (S:Finset ℤ) (F:(ℤ→Bool)→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=F (actualLabOccupation S a t)
def labCylinderBefore (S:Finset ℤ) (F:(ℤ→Bool)→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=F (labLeft S a t)
theorem actualLabCylinder_locallyRegAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→leftConstantAt (actualLabCylinder S F a) t (labCylinderBefore S F a t))∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualLabCylinder S F a v=actualLabCylinder S F a t):=by
  filter_upwards [actualLabLocallyRegAE S hS ρ hρ hρ1 p hp] with a henv
  let W:=Finset.Icc (-R) R
  constructor
  · intro t ht
    have hL:∀x:ℤ,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→actualLabOccupation S a v x=labLeft S a t x:=by
      intro x
      obtain ⟨l,hl,c,hc⟩:=henv.2.2.1 x t ht
      have he:labLeft S a t x=c:=localLeftValue_eq _ _ ⟨l,hl,hc⟩
      exact ⟨l,hl,fun v hv hvt=>(hc v hv hvt).trans he.symm⟩
    obtain ⟨r,hr,hR1⟩:=finiteIntLeftWindow (actualLabOccupation S a) (labLeft S a t) t ht hL W
    refine ⟨r,hr,fun v hv hvt=>?_⟩
    exact hF _ _ (fun x hx=>hR1 v hv hvt x (by unfold W;rw [Finset.mem_Icc];exact abs_le.mp hx))
  · intro t
    obtain ⟨r,hr,hR1⟩:=finiteIntRightWindow (fun v=>actualLabOccupation S a v) t (fun x=>henv.2.2.2 x t) W
    refine ⟨r,hr,fun v hv hvt=>?_⟩
    exact hF _ _ (fun x hx=>hR1 v hv hvt x (by unfold W;rw [Finset.mem_Icc];exact abs_le.mp hx))
theorem actualLabCylinder_jumpAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (F:(ℤ→Bool)→ℝ):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→
      (actualLabOccupation S a t=labLeft S a t→actualLabCylinder S F a t=labCylinderBefore S F a t)∧
      (∀u z:ℤ,legalArrowAt S a t u z→actualLabCylinder S F a t-labCylinderBefore S F a t=labArrowCoefficientBefore S (u-tagLeft S a t) z F a t):=by
  apply Eventually.of_forall
  intro a t ht
  constructor
  · intro h;unfold actualLabCylinder labCylinderBefore;rw [h]
  · intro u z h
    unfold actualLabCylinder labCylinderBefore labArrowCoefficientBefore
    rw [h.2.2.2.2]
    have he:tagLeft S a t+(u-tagLeft S a t)=u:=by ring
    rw [he]
#print axioms actualLabCylinder_locallyRegAE
#print axioms actualLabCylinder_jumpAE
end
end ASEP1D
