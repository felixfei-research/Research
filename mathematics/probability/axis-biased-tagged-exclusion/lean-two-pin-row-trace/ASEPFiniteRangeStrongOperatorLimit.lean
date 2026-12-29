import ASEPFiniteRangeNeumannStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepStrongOperatorLimitCLM {I E F:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (l:Filter I) [NeBot l]
    (A:I→E→L[ℂ] F) (C:ℝ) (hC:0≤C) (hA:∀ᶠi in l,‖A i‖≤C)
    (f:E→F) (hf:∀x,Tendsto (fun i=>A i x) l (𝓝 (f x))):
    ∃L:E→L[ℂ] F,(∀x,L x=f x)∧‖L‖≤C:=by
  have hadd(x y:E):f (x+y)=f x+f y:=by
    apply tendsto_nhds_unique (hf (x+y))
    exact ((hf x).add (hf y)).congr' (Eventually.of_forall fun i=>(map_add (A i) x y).symm)
  have hsmul(c:ℂ)(x:E):f (c • x)=c • f x:=by
    apply tendsto_nhds_unique (hf (c • x))
    exact ((hf x).const_smul c).congr' (Eventually.of_forall fun i=>(map_smul (A i) c x).symm)
  have hnorm(x:E):‖f x‖≤C*‖x‖:=by
    apply le_of_tendsto (hf x).norm
    filter_upwards [hA] with i hi
    exact ((A i).le_opNorm x).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg x))
  let lin:E→ₗ[ℂ] F:={toFun:=f,map_add':=hadd,map_smul':=hsmul}
  let L:=lin.mkContinuous C hnorm
  exact ⟨L,fun _=>rfl,ContinuousLinearMap.opNorm_le_bound L hC hnorm⟩

theorem asepScaledPerturbationStep {I H E Y:Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (l:Filter I) [NeBot l] (R S:I→Y→L[ℂ] (H×E)) (R₀:Y→L[ℂ] (H×E))
    (B:E→L[ℂ] Y) (δ:ℂ) (q C:ℝ) (hq:q<1) (hC:0≤C)
    (hR:∀ᶠi in l,‖δ • (R i).comp (B.comp (ContinuousLinearMap.snd ℂ H E))‖≤q)
    (hR₀:‖δ • R₀.comp (B.comp (ContinuousLinearMap.snd ℂ H E))‖<1)
    (hS:∀ᶠi in l,‖S i‖≤C)
    (hmodel:∀y,∀ᶠi in l,S i y=R i y+δ • R i (B ((S i y).2)))
    (hconv:∀y,Tendsto (fun i=>R i y) l (𝓝 (R₀ y)))
    (hmass:∀y,(R₀ y).1=0):
    ∃S₀:Y→L[ℂ] (H×E),‖S₀‖≤C∧(∀y,(S₀ y).1=0)∧
      (∀y,S₀ y=R₀ y+δ • R₀ (B ((S₀ y).2)))∧
      (∀y,Tendsto (fun i=>S i y) l (𝓝 (S₀ y))):=by
  let A:=fun i=>δ • (R i).comp (B.comp (ContinuousLinearMap.snd ℂ H E))
  let A₀:=δ • R₀.comp (B.comp (ContinuousLinearMap.snd ℂ H E))
  have hAx:∀x,Tendsto (fun i=>A i x) l (𝓝 (A₀ x)):=by
    intro x
    exact (hconv (B x.2)).const_smul δ
  have H(y:Y):∃x:H×E,x=R₀ y+A₀ x∧Tendsto (fun i=>S i y) l (𝓝 x):=
    asepNeumannStrongFixedPointFamily l A A₀ (fun i=>R i y) (fun i=>S i y) (R₀ y) q hq hR₀ hR (hmodel y) (hconv y) hAx
  choose f hf hlim using H
  obtain ⟨S₀,hS₀,hbound⟩:=asepStrongOperatorLimitCLM l S C hC hS f hlim
  refine ⟨S₀,hbound,?_,?_,?_⟩
  · intro y
    rw [hS₀ y]
    have h:=congrArg Prod.fst (hf y)
    change (f y).1=(R₀ y).1+δ • ((R₀ (B (f y).2)).1) at h
    -- The second term is just scalar multiplication on H.
    exact by simpa [hmass] using h
  · intro y
    rw [hS₀ y]
    exact hf y
  · intro y
    rw [hS₀ y]
    exact hlim y

#print axioms asepStrongOperatorLimitCLM
#print axioms asepScaledPerturbationStep
end
end ASEPTwoPin
