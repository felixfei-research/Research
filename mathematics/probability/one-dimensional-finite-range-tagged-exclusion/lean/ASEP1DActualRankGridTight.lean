import ASEP1DActualRankJointInitialCharacteristic
import ASEPGenericAllHorizonGridTightFromBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem genericScaledGrid_add {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X Y:NNReal→Ω→ℝ)
    (T:NNReal) (m:ℕ) (ε:ℝ):
    μ (actualPalmScaledGridModulusEvent (fun t a=>X t a+Y t a) T m ε)≤
      μ (actualPalmScaledGridModulusEvent X T m (ε/2))+μ (actualPalmScaledGridModulusEvent Y T m (ε/2)):=by
  apply le_trans _ (measure_union_le _ _)
  apply measure_mono
  intro a ha
  obtain ⟨j,t,ht,h⟩:=ha
  by_contra H
  let s:NNReal:=(j.val:NNReal)*(T/(m:NNReal))
  have hX:|X (s+t) a-X s a|≤ε/2*Real.sqrt (T:ℝ):=le_of_not_gt fun Hx=>H (Or.inl ⟨j,t,ht,Hx⟩)
  have hY:|Y (s+t) a-Y s a|≤ε/2*Real.sqrt (T:ℝ):=le_of_not_gt fun Hy=>H (Or.inr ⟨j,t,ht,Hy⟩)
  change ε*Real.sqrt (T:ℝ)< |X (s+t) a+Y (s+t) a-(X s a+Y s a)| at h
  rw [show X (s+t) a+Y (s+t) a-(X s a+Y s a)=(X (s+t) a-X s a)+(Y (s+t) a-Y s a) by ring] at h
  linarith [abs_add_le (X (s+t) a-X s a) (Y (s+t) a-Y s a)]
theorem actualRank_gridTight (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS4:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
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
  obtain ⟨K,hK,HK⟩:=rankDrift_scaledGridModulus ρ hρ hρ1 S hS hsym p hp hpos L hL hZ δ hδ hS4 hP e he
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
#print axioms genericScaledGrid_add
#print axioms actualRank_gridTight
end
end ASEP1D
