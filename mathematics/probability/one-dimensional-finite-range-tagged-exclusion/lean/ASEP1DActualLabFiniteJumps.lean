import ASEP1DFiniteLocalJumps
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem actualLabRight (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)
    (hfinite:∀N:ℕ,∀x:Site,(⨆W:Finset ℚ,actualPalmRatVariation N W x (asepFiniteRangeMarkedClampedEnv (embeddedSupport S) a))<⊤):
    (∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→tagPosition S a v=tagPosition S a t) ∧
    (∀x:ℤ,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualLabOccupation S a v x=actualLabOccupation S a t x):=by
  obtain ⟨r,hr,hc⟩:=asepFiniteRangeMarkedCountRegularizationRightConstant (embeddedSupport S) a t
  have hpos:∀v:NNReal,t≤v→v<r→tagPosition S a v=tagPosition S a t:=by
    intro v hv hvr;unfold tagPosition;rw [hc v hv hvr]
  refine ⟨⟨r,hr,hpos⟩,fun x=>?_⟩
  let y:=lineSite (squeeze (x-tagPosition S a t))
  obtain ⟨r',hr',hy⟩:=asepFiniteRangeMarkedEnvRightLocallyConstant (embeddedSupport S) a y t hfinite
  refine ⟨min r r',lt_min hr hr',fun v hv hvr=>?_⟩
  unfold actualLabOccupation labOccupation palmOccupation envAt
  rw [hpos v hv (hvr.trans_le (min_le_left _ _))]
  split_ifs
  · rfl
  · exact hy v hv (hvr.trans_le (min_le_right _ _))
theorem actualLabLocallyRegAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→∃l:NNReal,l<t∧∃X:ℤ,∀v:NNReal,l<v→v<t→tagPosition S a v=X)∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→tagPosition S a v=tagPosition S a t)∧
      (∀x:ℤ,∀t:NNReal,0<t→∃l:NNReal,l<t∧∃b:Bool,∀v:NNReal,l<v→v<t→actualLabOccupation S a v x=b)∧
      (∀x:ℤ,∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualLabOccupation S a v x=actualLabOccupation S a t x):=by
  unfold pathLaw
  filter_upwards [asepFiniteRangeMarkedExactTagJumpAE (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp),asepFiniteRangeMarkedEnvRatVariationFiniteAE (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp)] with a hj hf
  refine ⟨?_,fun t=>(actualLabRight S a t hf).1,?_,fun x t=>(actualLabRight S a t hf).2 x⟩
  · intro t ht
    obtain ⟨c,L,hc,hL,_⟩:=hj t ht
    obtain ⟨l,hl,he⟩:=(actualLabLeft S a t c L hc hL).1
    exact ⟨l,hl,tagPositionCount S c,he⟩
  · intro x t ht
    obtain ⟨c,L,hc,hL,_⟩:=hj t ht
    obtain ⟨l,hl,he⟩:=(actualLabLeft S a t c L hc hL).2 x
    exact ⟨l,hl,labOccupation (tagPositionCount S c) (lineConfig L) x,he⟩
theorem actualLabFiniteJumpsAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀T:NNReal,
      {t|t≤T∧localHasJump (tagPosition S a) t}.Finite ∧
      ∀V:Finset ℤ,{t|t≤T∧∃x∈V,localHasJump (fun u=>actualLabOccupation S a u x) t}.Finite:=by
  filter_upwards [actualLabLocallyRegAE S hS ρ hρ hρ1 p hp] with a h
  intro T
  refine ⟨localJumps_finite _ h.1 h.2.1 T,fun V=>?_⟩
  have he:{t|t≤T∧∃x∈V,localHasJump (fun u=>actualLabOccupation S a u x) t}=
      ⋃x∈(V:Set ℤ),{t|t≤T∧localHasJump (fun u=>actualLabOccupation S a u x) t}:=by
    ext t;simp only [Set.mem_setOf_eq,Set.mem_iUnion,Finset.mem_coe]
    tauto
  rw [he]
  exact V.finite_toSet.biUnion (fun x hx=>localJumps_finite _ (h.2.2.1 x) (h.2.2.2 x) T)
#print axioms actualLabRight
#print axioms actualLabLocallyRegAE
#print axioms actualLabFiniteJumpsAE
end
end ASEP1D
