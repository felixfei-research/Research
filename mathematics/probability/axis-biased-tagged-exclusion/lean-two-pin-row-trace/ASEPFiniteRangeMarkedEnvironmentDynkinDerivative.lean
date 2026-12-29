import ASEPFiniteRangeMarkedEnvironmentDynkinSemigroup
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedEnvCylinderRightError (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (s t:ℝ) (hs:0≤s) (hst:s≤t):
    let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
    let V1:=asepFiniteRangeCylinderSupport D V
    let g1:=asepFiniteRangeCylinderGenerator ρ D p V g
    let G:=asepFiniteRangeMarkedEnvCylinder D ρ V1 g1
    let M:=actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D V1) (asepFiniteRangeCylinderGenerator ρ D p V1 g1)
    ‖asepFiniteRangeMarkedSupTime D p hp t F-asepFiniteRangeMarkedSupTime D p hp s F-
      ((t-s:ℝ):ℂ)•asepFiniteRangeMarkedSupTime D p hp s G‖≤M*(t-s)^2/2:=by
  dsimp only
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  have he:asepFiniteRangeMarkedSupTime D p hp t F-asepFiniteRangeMarkedSupTime D p hp s F-((t-s:ℝ):ℂ)•asepFiniteRangeMarkedSupTime D p hp s G=
    asepFiniteRangeMarkedSupTime D p hp s (asepFiniteRangeMarkedSupTime D p hp (t-s) F-F-((t-s:ℝ):ℂ)•G):=by
    rw [map_sub,map_sub,map_smul,←ContinuousLinearMap.mul_apply,←asepFiniteRangeMarkedSupTimeAdd D p hp s (t-s) hs (sub_nonneg.mpr hst)]
    rw [show s+(t-s)=t by ring]
  change ‖asepFiniteRangeMarkedSupTime D p hp t F-asepFiniteRangeMarkedSupTime D p hp s F-((t-s:ℝ):ℂ)•asepFiniteRangeMarkedSupTime D p hp s G‖≤_
  rw [he]
  exact (asepFiniteRangeMarkedSupTimeContract D p hp s _).trans
    (asepFiniteRangeMarkedEnvCylinderTaylor D ρ hρ hρ1 p hp hpos V g hG (t-s) (sub_nonneg.mpr hst))

theorem asepFiniteRangeMarkedEnvCylinderRightDerivative (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (s:ℝ) (hs:0≤s):
    HasDerivWithinAt (fun t=>asepFiniteRangeMarkedSupTime D p hp t (asepFiniteRangeMarkedEnvCylinder D ρ V g))
      (asepFiniteRangeMarkedSupTime D p hp s (asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g))) (Ioi s) s:=by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let M:=actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D (asepFiniteRangeCylinderSupport D V))
    (asepFiniteRangeCylinderGenerator ρ D p (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g))
  have hM:0≤M:=(norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ (Real.sqrt (ρ*(1-ρ))) _ _ (fun _=>false))
  let δ:=ε/(M+1)
  have hδ:0<δ:=by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show s<s+δ by linarith))] with t ht hts
  have ht':s<t:=ht
  have hts':t-s<δ:=sub_lt_iff_lt_add.mpr (by simpa [add_comm] using hts)
  have H:=asepFiniteRangeMarkedEnvCylinderRightError D ρ hρ hρ1 p hp hpos V g hG s t hs ht'.le
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht'.le)]
  change ‖asepFiniteRangeMarkedSupTime D p hp t (asepFiniteRangeMarkedEnvCylinder D ρ V g)-asepFiniteRangeMarkedSupTime D p hp s (asepFiniteRangeMarkedEnvCylinder D ρ V g)-
    ((t-s:ℝ):ℂ)•asepFiniteRangeMarkedSupTime D p hp s (asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g))‖≤_
  apply H.trans
  have hmul:(t-s)*(M+1)<ε:=(lt_div_iff₀ (by positivity:0<M+1)).mp hts'
  calc
    M*(t-s)^2/2=(M*(t-s)/2)*(t-s):=by ring
    _≤ε*(t-s):=mul_le_mul_of_nonneg_right (by nlinarith [sub_nonneg.mpr ht'.le]) (sub_nonneg.mpr ht'.le)

#print axioms asepFiniteRangeMarkedEnvCylinderRightError
#print axioms asepFiniteRangeMarkedEnvCylinderRightDerivative
end
end ASEPTwoPin
