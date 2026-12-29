import ASEPActualPalmMarkedEnvironmentDynkinSemigroup
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedEnvCylinderRightError (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (s t:ℝ) (hs:0≤s) (hst:s≤t):
    let F:=actualPalmMarkedEnvCylinder ρ V g
    let V1:=actualPalmCylinderSupport V
    let g1:=actualPalmCylinderGenerator ρ p V g
    let G:=actualPalmMarkedEnvCylinder ρ V1 g1
    let M:=actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport V1) (actualPalmCylinderGenerator ρ p V1 g1)
    ‖actualPalmMarkedSupTime p hp t F-actualPalmMarkedSupTime p hp s F-
      ((t-s:ℝ):ℂ)•actualPalmMarkedSupTime p hp s G‖≤M*(t-s)^2/2:=by
  dsimp only
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  have he:actualPalmMarkedSupTime p hp t F-actualPalmMarkedSupTime p hp s F-((t-s:ℝ):ℂ)•actualPalmMarkedSupTime p hp s G=
    actualPalmMarkedSupTime p hp s (actualPalmMarkedSupTime p hp (t-s) F-F-((t-s:ℝ):ℂ)•G):=by
    rw [map_sub,map_sub,map_smul,←ContinuousLinearMap.mul_apply,←actualPalmMarkedSupTimeAdd p hp s (t-s) hs (sub_nonneg.mpr hst)]
    rw [show s+(t-s)=t by ring]
  change ‖actualPalmMarkedSupTime p hp t F-actualPalmMarkedSupTime p hp s F-((t-s:ℝ):ℂ)•actualPalmMarkedSupTime p hp s G‖≤_
  rw [he]
  exact (actualPalmMarkedSupTimeContract p hp s _).trans
    (actualPalmMarkedEnvCylinderTaylor ρ hρ hρ1 p hp hpos V g hG (t-s) (sub_nonneg.mpr hst))

theorem actualPalmMarkedEnvCylinderRightDerivative (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (s:ℝ) (hs:0≤s):
    HasDerivWithinAt (fun t=>actualPalmMarkedSupTime p hp t (actualPalmMarkedEnvCylinder ρ V g))
      (actualPalmMarkedSupTime p hp s (actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g))) (Ioi s) s:=by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let M:=actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport (actualPalmCylinderSupport V))
    (actualPalmCylinderGenerator ρ p (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g))
  have hM:0≤M:=(norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ (Real.sqrt (ρ*(1-ρ))) _ _ (fun _=>false))
  let δ:=ε/(M+1)
  have hδ:0<δ:=by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show s<s+δ by linarith))] with t ht hts
  have ht':s<t:=ht
  have hts':t-s<δ:=sub_lt_iff_lt_add.mpr (by simpa [add_comm] using hts)
  have H:=actualPalmMarkedEnvCylinderRightError ρ hρ hρ1 p hp hpos V g hG s t hs ht'.le
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht'.le)]
  change ‖actualPalmMarkedSupTime p hp t (actualPalmMarkedEnvCylinder ρ V g)-actualPalmMarkedSupTime p hp s (actualPalmMarkedEnvCylinder ρ V g)-
    ((t-s:ℝ):ℂ)•actualPalmMarkedSupTime p hp s (actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g))‖≤_
  apply H.trans
  have hmul:(t-s)*(M+1)<ε:=(lt_div_iff₀ (by positivity:0<M+1)).mp hts'
  calc
    M*(t-s)^2/2=(M*(t-s)/2)*(t-s):=by ring
    _≤ε*(t-s):=mul_le_mul_of_nonneg_right (by nlinarith [sub_nonneg.mpr ht'.le]) (sub_nonneg.mpr ht'.le)

#print axioms actualPalmMarkedEnvCylinderRightError
#print axioms actualPalmMarkedEnvCylinderRightDerivative
end
end ASEPTwoPin
