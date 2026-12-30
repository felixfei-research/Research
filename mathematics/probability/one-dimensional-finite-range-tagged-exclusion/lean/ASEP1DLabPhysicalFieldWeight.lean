import ASEP1DActualHeightGridTail
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labFieldWeight (S:Finset ℤ) (q:ℤ→ℤ→ℝ) (b z:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  q (tagPosition S a t+b) z
theorem labFieldWeight_joint (S:Finset ℤ) (q:ℤ→ℤ→ℝ) (b z:ℤ):
    Measurable (Function.uncurry (labFieldWeight S q b z)):=by
  have hq:Measurable (fun x:ℤ=>q x z):=measurable_of_countable _
  exact hq.comp ((tagPosition_jointMeasurable S).add measurable_const)
theorem labFieldWeight_adapted (S:Finset ℤ) (q:ℤ→ℤ→ℝ) (b z:ℤ) (t:NNReal):
    @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) (fun a=>labFieldWeight S q b z a t):=by
  have hq:Measurable (fun x:ℤ=>q x z):=measurable_of_countable _
  exact (hq.comp ((tagPosition_adapted S t).add measurable_const)).stronglyMeasurable
theorem labFieldWeight_regAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (q:ℤ→ℤ→ℝ):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀b z:ℤ,
      (∀t:NNReal,0<t→leftConstantAt (labFieldWeight S q b z a) t (q (tagLeft S a t+b) z))∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→labFieldWeight S q b z a v=labFieldWeight S q b z a t):=by
  filter_upwards [actualLabLocallyRegAE S hS ρ hρ hρ1 p hp] with a h
  intro b z
  constructor
  · intro t ht
    obtain ⟨l,hl,X,hX⟩:=h.1 t ht
    have hL:tagLeft S a t=X:=localLeftValue_eq _ _ ⟨l,hl,hX⟩
    refine ⟨l,hl,fun v hv hvt=>?_⟩
    unfold labFieldWeight
    rw [hX v hv hvt,hL]
  · intro t
    obtain ⟨r,hr,hX⟩:=h.2.1 t
    refine ⟨r,hr,fun v hv hvt=>?_⟩
    unfold labFieldWeight
    rw [hX v hv hvt]
theorem labFieldWeight_compensation (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:ℤ→ℤ→ℝ) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C)
    (b:ℤ) (i:{z:Site//z∈embeddedSupport S})
    (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    let g:=labFieldWeight S q b i.val.1
    Integrable (fun a=>relativeArrowWeightedCount S b i a s t (g a)) (pathLaw S ρ hρ hρ1 p hp)∧
    (∫a in B,relativeArrowWeightedCount S b i a s t (g a) ∂pathLaw S ρ hρ hρ1 p hp)=
    (∫a in B,(∫v in (s:ℝ)..(t:ℝ),g a v.toNNReal*relativeArrowRateAt S p b i a v.toNNReal) ∂pathLaw S ρ hρ hρ1 p hp):=by
  let g:=labFieldWeight S q b i.val.1
  have ha:=labFieldWeight_adapted S q b i.val.1
  have hm:=labFieldWeight_joint S q b i.val.1
  have hb:∀a v,|g a v|≤C:=fun a v=>hBq _ _
  have hr:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→∃r,leftConstantAt (g a) t r)∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→g a v=g a t):=by
    filter_upwards [labFieldWeight_regAE S hS ρ hρ hρ1 p hp q] with a h
    exact ⟨fun t ht=>⟨_,(h b i.val.1).1 t ht⟩,(h b i.val.1).2⟩
  refine ⟨?_,relativeArrowWeighted_compensation S hS ρ hρ hρ1 p hp hpos b i s t hst B hB g ha hm C hC hb hr⟩
  by_cases hb:b=0
  · simp only [relativeArrowWeightedCount,hb,if_true]
    simpa [g,hb] using actualTagArrowWeightedCount_integrable S hS ρ hρ hρ1 p hp i s t hst g ha C hC (fun a v=>hBq _ _) hr
  · simp only [relativeArrowWeightedCount,hb,if_false]
    exact actualRelativeBulkWeightedCount_integrable S hS ρ hρ hρ1 p hp hpos b i.val.1 hb (embeddedDirection_mem S i) s t hst g ha C hC (fun a v=>hBq _ _) hr
#print axioms labFieldWeight_joint
#print axioms labFieldWeight_adapted
#print axioms labFieldWeight_regAE
#print axioms labFieldWeight_compensation
end
end ASEP1D
