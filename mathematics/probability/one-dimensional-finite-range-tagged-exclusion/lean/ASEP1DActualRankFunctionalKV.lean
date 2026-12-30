import ASEP1DMarkedRankFunctionalComparison
import ASEP1DActualRankStrongKV
import ASEP1DMarkedEnvDriftTerminalLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 7000000
theorem actualRankFunctionalKV (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS4:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    ∃j:LineJumpL2 ρ hρ hρ1 S,∃F:ℕ→LineCylinderSpace,
    Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j)∧
    ∃M:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ,
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let N:=fun t a=>actualRankMartingale S p hp t a+M t a
    Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×NNReal=>M z.2 z.1)∧
    asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) μ N∧
    (∀t,MemLp (N t) 2 μ)∧
    (∀t,∃hG:MemLp (M t) 2 μ,Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L (by omega) hZ (F n) t) atTop (𝓝 (hG.toLp _))∧
      ‖hG.toLp (M t)‖^2=(t:ℝ)*‖j‖^2)∧
    (∀ᵐa∂μ,(∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>N v.toNNReal a) (𝓝[≥] t) (𝓝 (N t.toNNReal a)))∧
      (∀t:ℝ,0<t→∃u:ℝ,Tendsto (fun v:ℝ=>N v.toNNReal a) (𝓝[<] t) (𝓝 u)))∧
    ∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ) < |(actualOrderRank S a t:ℝ)-N t a|}) atTop (𝓝 0):=by
  obtain ⟨U,J,j,hj,hFamily,hMass,hStrong⟩:=actualRankStrongKV ρ hρ hρ1 S p hp δ hδ hS4 hP hS hsym L hL hZ hpos hm
  obtain ⟨g,hg,hlim⟩:=mem_closure_iff_seq_limit.mp hj
  choose F hF using fun n=>LinearMap.mem_range.mp (hg n)
  have hJ:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j):=by
    apply hlim.congr
    intro n
    exact (hF n).symm
  obtain ⟨R,hR,r,hr,hJoint,hAd,hG,hMar,hCad⟩:=lineMarkedCompletedEnvPath ρ hρ hρ1 S hS p hp hpos L (by omega) hZ j F hJ
  let M:=asepFiniteRangeMarkedCompletedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (fun n=>lineCylinderWindow (R n)) (fun n=>lineCylinderCoeff ρ (R n) (F n).1) r
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let N:=fun t a=>actualRankMartingale S p hp t a+M t a
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hM:asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) μ M:=⟨hAd,fun t=>(hG t).choose.integrable (by norm_num),hMar⟩
  have hL2:∀t,∃hG:MemLp (M t) 2 μ,Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L (by omega) hZ (F n) t) atTop (𝓝 (hG.toLp _)):=fun t=>⟨(hG t).choose,(hG t).choose_spec.1⟩
  have hTerm:=lineMarkedEnv_driftTerminalLimit ρ hρ hρ1 S hS p hp hpos L (by omega) hZ
      (rankDriftCylinderVector S hS p hp L (by omega) hZ) j F hJ (fun t=>(hL2 t).choose.toLp (M t))
      (fun t=>(hL2 t).choose_spec) U J (fun s=>(hFamily s).2) hMass hStrong
  have hFunc:=lineMarkedRank_functionalComparison ρ hρ hρ1 S hS hsym p hp hpos L hL hZ δ hδ hS4 hP j F R hR hJ M hM hL2 (hCad.mono (fun a ha=>ha.2.1)) hTerm
  refine ⟨j,F,hJ,M,hJoint,asepFiniteRangeMarkedNaturalMartingaleAdd _ μ _ _ (actualRankMartingale_natural S hS ρ hρ hρ1 p hp hpos) hM,fun t=>(actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos t).add (hG t).choose,hG,?_,?_⟩
  · filter_upwards [hCad,actualRankMartingale_cadlagAE S hS ρ hρ hρ1 p hp] with a ha hb
    constructor
    · intro t ht
      exact (hb.1 t ht).add (ha.2.1 t ht)
    · intro t ht
      obtain ⟨u,hu⟩:=hb.2 t ht
      obtain ⟨v,hv⟩:=ha.2.2 t ht
      exact ⟨u+v,hu.add hv⟩
  · intro ε hε
    apply (hFunc ε hε).congr'
    apply Eventually.of_forall
    intro T
    apply measure_congr
    filter_upwards [actualRankMartingale_exactAllAE S hS ρ hρ hρ1 p hp,actualOrderRank_initial S ρ hρ hρ1 p hp] with a ha h0
    apply propext
    change (∃ t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ)< |lineCylinderIntegral true S (rankDriftCylinderVector S hS p hp L (by omega) hZ) t a-M t a|) ↔ (∃ t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ)< |(actualOrderRank S a t:ℝ)-N t a|)
    apply exists_congr
    intro t
    have he: (actualOrderRank S a t:ℝ)-N t a=lineCylinderIntegral true S (rankDriftCylinderVector S hS p hp L (by omega) hZ) t a-M t a:=by
      unfold N
      rw [ha t,h0,sub_zero]
      change _ = actualRankDriftIntegral S p a 0 t-M t a
      ring
    rw [he]
#print axioms actualRankFunctionalKV
end
end ASEP1D
