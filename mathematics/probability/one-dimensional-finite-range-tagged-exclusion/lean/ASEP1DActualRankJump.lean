import ASEP1DNetCurrentLeft
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
def rankBefore (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℤ:=
  orderedIntervalCount (labLeft S a t) 0 (tagLeft S a t)-netCurrentBefore S a 0 t
theorem rankBefore_leftConstant (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (ht:0<t)
    (hX:∃X,leftConstantAt (tagPosition S a) t X)
    (hζ:∀x:ℤ,∃b,leftConstantAt (fun v=>actualLabOccupation S a v x) t b)
    (hf:(cutCrossingTimes S a 0 t).Finite):
    leftConstantAt (actualOrderRank S a) t (rankBefore S a t):=by
  obtain ⟨l,hl,hX'⟩:=localLeftValue_constant _ _ hX
  obtain ⟨r,hr,hζ'⟩:=labInterval_leftConstant S a 0 (tagLeft S a t) t ht hζ
  obtain ⟨u,hu,hnet⟩:=netCurrentBefore_leftConstant S a 0 t ht hf
  refine ⟨max l (max r u),max_lt hl (max_lt hr hu),fun v hv hvt=>?_⟩
  unfold actualOrderRank rankBefore
  have hx:tagPosition S a v=tagLeft S a t:=hX' v ((le_max_left _ _).trans_lt hv) hvt
  rw [hx,hζ' v (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hv) hvt,
    hnet v (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hv) hvt]
theorem actualRankJump_formula (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (ht:0<t)
    (hf:(cutCrossingTimes S a 0 t).Finite)
    (h:actualLabOccupation S a t=labLeft S a t∨∃u z:ℤ,legalArrowAt S a t u z):
    actualOrderRank S a t-rankBefore S a t=
      orderedIntervalCount (actualLabOccupation S a t) (tagLeft S a t) (tagPosition S a t)-currentAt S a t (tagLeft S a t):=by
  unfold actualOrderRank rankBefore labIntervalCount
  have hC:=netCurrent_jump S a 0 t ht hf
  have hA:=orderedIntervalCount_add (actualLabOccupation S a t) 0 (tagLeft S a t) (tagPosition S a t)
  have hB:orderedIntervalCount (actualLabOccupation S a t) 0 (tagLeft S a t)-orderedIntervalCount (labLeft S a t) 0 (tagLeft S a t)=currentAt S a t 0-currentAt S a t (tagLeft S a t):=by
    rcases h with he|⟨u,z,he⟩
    · have hn:=noLegalArrow_if_unchanged S a t he
      unfold currentAt
      rw [dif_neg hn,dif_neg hn,he];simp
    · rw [currentAt_legal S a t 0 u z he,currentAt_legal S a t (tagLeft S a t) u z he,he.2.2.2.2]
      exact localCutConservation (labLeft S a t) u (u+z) 0 (tagLeft S a t) he.2.2.1 he.2.2.2.1
  omega
theorem actualRankJump_formulaAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→
      leftConstantAt (actualOrderRank S a) t (rankBefore S a t)∧
      actualOrderRank S a t-rankBefore S a t=
      orderedIntervalCount (actualLabOccupation S a t) (tagLeft S a t) (tagPosition S a t)-currentAt S a t (tagLeft S a t):=by
  filter_upwards [actualLabJump_leftValueAE S hS ρ hρ hρ1 p hp,actualLabLocallyRegAE S hS ρ hρ hρ1 p hp,cutCrossingTimes_finiteAE S hS ρ hρ hρ1 p hp] with a hj hr hf
  intro t ht
  have hX:∃X,leftConstantAt (tagPosition S a) t X:=by
    obtain ⟨l,hl,X,hX⟩:=hr.1 t ht;exact ⟨X,l,hl,hX⟩
  have hζ:∀x:ℤ,∃b,leftConstantAt (fun v=>actualLabOccupation S a v x) t b:=by
    intro x;obtain ⟨l,hl,b,hb⟩:=hr.2.2.1 x t ht;exact ⟨b,l,hl,hb⟩
  refine ⟨rankBefore_leftConstant S a t ht hX hζ (hf 0 t),actualRankJump_formula S a t ht (hf 0 t) ?_⟩
  rcases hj t ht with he|⟨z,hz,x,hn,h1,h2,h3,h4⟩
  · exact Or.inl he.2
  · exact Or.inr ⟨x,z,hz,hn,h1,h2,h3⟩
#print axioms rankBefore_leftConstant
#print axioms actualRankJump_formula
#print axioms actualRankJump_formulaAE
end
end ASEP1D
