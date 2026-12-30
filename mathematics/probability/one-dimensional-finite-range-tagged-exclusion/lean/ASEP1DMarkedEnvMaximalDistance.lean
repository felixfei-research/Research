import ASEP1DActualRankScaledModuli
import ASEPFiniteRangeMarkedCompletedEnvMaximalDistance
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem lineMarkedDynkin_limitDistance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (j:LineJumpL2 ρ hρ hρ1 S) (F:ℕ→LineCylinderSpace)
    (hJ:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j))
    (T:NNReal) (M:LinePathL2 S ρ hρ hρ1 p hp)
    (hM:Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) T) atTop (𝓝 M)) (n:ℕ):
    ‖lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) T-M‖=
      Real.sqrt (T:ℝ)*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)-j‖:=by
  have H1:=((tendsto_const_nhds (x:=lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) T)).sub hM).norm
  have H2:=(tendsto_const_nhds (x:=Real.sqrt (T:ℝ))).mul ((tendsto_const_nhds (x:=lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n))).sub hJ).norm
  apply tendsto_nhds_unique H1
  apply H2.congr
  intro k
  simp only [←dist_eq_norm]
  exact (lineDynkinL2_dist true S hS ρ hρ hρ1 p hp hpos L hL hZ (F n) (F k) T).symm
theorem lineMarkedEnvMaximalDistance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (j:LineJumpL2 ρ hρ hρ1 S) (F:ℕ→LineCylinderSpace) (R:ℕ→ℤ)
    (hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1)
    (hJ:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j))
    (M:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hM:asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) (pathLaw S ρ hρ hρ1 p hp) M)
    (hL2:∀t,∃hG:MemLp (M t) 2 (pathLaw S ρ hρ hρ1 p hp),
      Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) t) atTop (𝓝 (hG.toLp _)))
    (hRc:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)))
    (n:ℕ) (T:NNReal) (ε:ℝ) (he:0<ε):
    (pathLaw S ρ hρ hρ1 p hp)
      {a|∃s:NNReal,s≤T∧ε < |asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R n)) (lineCylinderCoeff ρ (R n) (F n).1) s a-M s a|}
      ≤ENNReal.ofReal ((T:ℝ)*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)-j‖^2/ε^2):=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let V:=lineCylinderWindow (R n)
  let g:=lineCylinderCoeff ρ (R n) (F n).1
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hq:=embeddedRate_nonneg p hp
  have hqp:0<∑z∈D,q z:=by unfold D q;rw [embeddedSupport_total];exact hpos
  have hg:=lineCylinderCoeff_support ρ (R n) (F n).1
  let C:=asepFiniteRangeMarkedEnvMartingale D ρ q V g
  let f:=fun t a=>C t a-M t a
  have hCI(t:NNReal):Integrable (C t) μ:=asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 q hq hqp V g t
  have hCM:∀s t,s≤t→∀B,@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B→(∫a in B,C t a∂μ)=∫a in B,C s a∂μ:= (asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 q hq hqp V g hg).2.2
  have hf:∀t,MemLp (f t) 2 μ:=fun t=>(asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 q hq hqp V g t).sub (hL2 t).choose
  have hAd:∀t,@StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast D t) (f t):=fun t=>(asepFiniteRangeMarkedEnvMartingaleAdapted D ρ q V g t).sub (hM.1 t)
  have hMar:∀s t,s≤t→∀B,@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B→∫a in B,f t a-f s a ∂μ=0:=by
    intro s t hst B hB
    have hI:∀v,Integrable (f v) μ:=fun v=>(hf v).integrable (by norm_num)
    rw [integral_sub (hI t).integrableOn (hI s).integrableOn]
    unfold f
    rw [integral_sub (hCI t).integrableOn (hM.2.1 t).integrableOn,integral_sub (hCI s).integrableOn (hM.2.1 s).integrableOn,hCM s t hst B hB,hM.2.2 s t hst B hB,sub_self]
  have hRc':∀ᵐa∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>f v.toNNReal a) (𝓝[≥] t) (𝓝 (f t.toNNReal a)):=by
    filter_upwards [asepFiniteRangeMarkedEnvMartingaleRightContinuousAE D ρ hρ hρ1 q hq hqp V g,hRc] with a h1 h2
    intro t ht
    exact (h1 t ht).sub (h2 t ht)
  have H:=actualPalmL2RightContinuousMaximal μ (asepFiniteRangeMarkedNaturalPast D) (asepFiniteRangeMarkedNaturalPastMono D) (asepFiniteRangeMarkedNaturalPastLE D) f hf hAd hMar hRc' ε he T
  have e:lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) T=asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 q hq hqp V g T:=
    lineMarkedLiftedDynkin_L2 ρ hρ hρ1 S hS p hp hpos L (R n) hL (hR n).1 hZ (F n) (hR n).2 T
  have hDist:=lineMarkedDynkin_limitDistance ρ hρ hρ1 S hS p hp hpos L hL hZ j F hJ T ((hL2 T).choose.toLp (M T)) (hL2 T).choose_spec n
  let c:LinePathL2 S ρ hρ hρ1 p hp:=asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 q hq hqp V g T
  change lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) T=c at e
  rw [e] at hDist
  have hE:(∫a,(f T a)^2∂μ)= (T:ℝ)*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)-j‖^2:=by
    rw [←actualPalmRealLpSquareIntegral μ _ (hf T)]
    change ‖((asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 q hq hqp V g T).sub (hL2 T).choose).toLp (C T-M T)‖^2=_
    rw [MemLp.toLp_sub]
    change ‖c-(hL2 T).choose.toLp (M T)‖^2=_
    rw [hDist,mul_pow,Real.sq_sqrt (NNReal.coe_nonneg T)]
  rw [hE] at H
  exact H
#print axioms lineMarkedDynkin_limitDistance
#print axioms lineMarkedEnvMaximalDistance
end
end ASEP1D
