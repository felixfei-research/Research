import ASEP1DActualAmbientTagWeighted
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def actualAmbientCylinder (S:Finset ℤ) (F:(ℤ→Bool)→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=F (actualAmbientOrderEnv S a t)
def ambientCylinderBefore (S:Finset ℤ) (F:(ℤ→Bool)→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=F (ambientOrderEnvBefore S a t)
theorem actualAmbientCylinder_locallyRegAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→leftConstantAt (actualAmbientCylinder S F a) t (ambientCylinderBefore S F a t))∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualAmbientCylinder S F a v=actualAmbientCylinder S F a t):=by
  filter_upwards [actualAmbientEnvCoord_locallyRegAE S hS ρ hρ hρ1 p hp] with a henv
  let W:=Finset.Icc (-R) R
  constructor
  · intro t ht
    obtain ⟨r,hr,hR1⟩:=finiteIntLeftWindow (fun v=>palmOccupation (actualAmbientOrderEnv S a v)) (palmOccupation (ambientOrderEnvBefore S a t)) t ht (fun x=>(henv x).1 t ht) W
    refine ⟨r,hr,fun v hv hvt=>?_⟩
    exact hF _ _ (fun x hx=>hR1 v hv hvt x (by unfold W;rw [Finset.mem_Icc];exact abs_le.mp hx))
  · intro t
    obtain ⟨r,hr,hR1⟩:=finiteIntRightWindow (fun v=>palmOccupation (actualAmbientOrderEnv S a v)) t (fun x=>(henv x).2 t) W
    refine ⟨r,hr,fun v hv hvt=>?_⟩
    exact hF _ _ (fun x hx=>hR1 v hv hvt x (by unfold W;rw [Finset.mem_Icc];exact abs_le.mp hx))
theorem actualAmbientCylinder_jumpAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (F:(ℤ→Bool)→ℝ):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→
      (actualLabOccupation S a t=labLeft S a t→actualAmbientCylinder S F a t=ambientCylinderBefore S F a t)∧
      (∀u z:ℤ,legalArrowAt S a t u z→actualAmbientCylinder S F a t-ambientCylinderBefore S F a t=ambientArrowCoefficientBefore S (u-tagLeft S a t) z F a t):=by
  filter_upwards [actualAmbientOrderEnv_labAE S hS ρ hρ hρ1 p hp,ambientOrderEnvBefore_labAE S hS ρ hρ hρ1 p hp,actualOrderPosition_jumpBoundAE S hS ρ hρ hρ1 p hp,actualAmbientArrow_updateAE S hS ρ hρ hρ1 p hp] with a he hL hpos hupdate
  intro t ht
  constructor
  · intro h
    unfold actualAmbientCylinder ambientCylinderBefore
    congr 1
    funext x
    have H1:=he t (unsqueeze x)
    have H2:=hL t ht (unsqueeze x)
    simp only [palmOccupation,if_neg (unsqueeze_nonzero x),squeeze_unsqueeze] at H1 H2
    rw [H1,H2,h,(hpos t ht 0).1 h]
  · intro u z h
    unfold actualAmbientCylinder ambientCylinderBefore ambientArrowCoefficientBefore ambientTagOffsetBefore
    rw [hupdate t ht u z h]
    congr 3
    ring
#print axioms actualAmbientCylinder_locallyRegAE
#print axioms actualAmbientCylinder_jumpAE
end
end ASEP1D
