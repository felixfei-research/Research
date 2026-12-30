import ASEP1DActualRankGridTight
import ASEP1DActualRankJointInitialCharacteristicGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRank_gridTight_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z):
    asepAllHorizonGridTight (pathLaw S ρ hρ hρ1 p hp) (fun t a=>(actualOrderRank S a t:ℝ)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let X:=actualRankMartingale S p hp
  let Y:=lineCylinderIntegral true S (rankDriftCylinderVector S hS p hp L (by omega) hZ)
  let F:=fun t a=>(actualOrderRank S a t:ℝ)
  apply asepAllHorizonGridTightFromBound μ F
  intro ε hε d hd
  let e:=Real.sqrt (d/128)*(ε/2/4)
  have he:0<e:=by unfold e;positivity
  obtain ⟨C,hC,HC⟩:=rankMartingale_scaledGridModulus S hS ρ hρ hρ1 p hp hpos
  obtain ⟨K,hK,HK⟩:=rankDrift_scaledGridModulus_general ρ hρ hρ1 S hS hsym p hp hpos L hL hZ δ hδ hControl e he
  refine ⟨C/(ε/2)^4+K/(ε/2/2)^4,by positivity,?_⟩
  intro m hm
  filter_upwards [eventually_gt_atTop (0:NNReal)] with T hT
  have hT0:0<(T:ℝ):=by exact_mod_cast hT
  have hEq:μ (actualPalmScaledGridModulusEvent F T m ε)=μ (actualPalmScaledGridModulusEvent (fun t a=>X t a+Y t a) T m ε):=by
    apply measure_congr
    filter_upwards [actualRankMartingale_exactAllAE S hS ρ hρ hρ1 p hp,actualOrderRank_initial S ρ hρ hρ1 p hp] with a ha hb
    have he:∀t,F t a=X t a+Y t a:=by
      intro t;unfold F X Y
      rw [ha t,hb,sub_zero]
      change _= (actualOrderRank S a t:ℝ)-actualRankDriftIntegral S p a 0 t+actualRankDriftIntegral S p a 0 t
      ring
    unfold actualPalmScaledGridModulusEvent
    apply propext
    change (∃j:Fin m,∃t:NNReal,t≤T/(m:NNReal)∧ε*Real.sqrt (T:ℝ)< |F ((j.val:NNReal)*(T/(m:NNReal))+t) a-F ((j.val:NNReal)*(T/(m:NNReal))) a|) ↔ _
    simp_rw [he]
    rfl
  rw [hEq]
  apply (genericScaledGrid_add μ X Y T m ε).trans
  have H1:=HC T hT m hm (ε/2) (by positivity)
  have H2:=HK T hT m hm (ε/2) (by positivity)
  have heq:128*e^2/(ε/2/4)^2=d:=by unfold e;rw [mul_pow,Real.sq_sqrt (by positivity)];field_simp
  rw [heq] at H2
  apply (add_le_add H1 H2).trans
  rw [←add_assoc,←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add_right
  apply ENNReal.ofReal_le_ofReal
  have hm0:0<(m:ℝ):=by exact_mod_cast hm
  have hE:1/(m:ℝ)+1/(T:ℝ)≤1/(m:ℝ)+4/(T:ℝ)+4*(m:ℝ)/(T:ℝ)^2:=by rw [show 4/(T:ℝ)=4*(1/(T:ℝ)) by ring];linarith [show 0≤4*(m:ℝ)/(T:ℝ)^2 by positivity,show 0≤1/(T:ℝ) by positivity]
  have heq':C*(1/(m:ℝ)+1/(T:ℝ))/(ε/2)^4+K*(1/(m:ℝ)+1/(T:ℝ))/(ε/2/2)^4=(C/(ε/2)^4+K/(ε/2/2)^4)*(1/(m:ℝ)+1/(T:ℝ)):=by ring
  rw [heq']
  exact mul_le_mul_of_nonneg_left hE (by positivity)
#print axioms actualRank_gridTight_general
end
end ASEP1D
