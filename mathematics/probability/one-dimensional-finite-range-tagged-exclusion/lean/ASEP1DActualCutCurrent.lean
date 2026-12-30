import ASEP1DActualLeftValues
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
def legalArrowAt (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (u z:ℤ):Prop:=
  z∈S ∧ z≠0 ∧ labLeft S a t u=true∧labLeft S a t (u+z)=false∧actualLabOccupation S a t=ordinaryJump (labLeft S a t) u (u+z)
theorem legalArrow_departure (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (u z:ℤ)
    (h:legalArrowAt S a t u z):actualLabOccupation S a t u=false:=by
  rw [h.2.2.2.2];simp [ordinaryJump,show u≠u+z by have hz:=h.2.1;omega]
theorem legalArrow_destination (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (u z:ℤ)
    (h:legalArrowAt S a t u z):actualLabOccupation S a t (u+z)=true:=by
  rw [h.2.2.2.2];simp [ordinaryJump]
theorem legalArrow_unique (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (u z v w:ℤ)
    (h:legalArrowAt S a t u z) (h':legalArrowAt S a t v w):u=v∧z=w:=by
  have hu:=legalArrow_departure S a t u z h
  have hub:=h.2.2.1
  have huv:u=v:=by
    rw [h'.2.2.2.2] at hu
    unfold ordinaryJump at hu
    by_cases hh:u=v+w
    · simp [hh] at hu
    · by_cases hh':u=v
      · exact hh'
      · simp [hh,hh',hub] at hu
  subst v
  refine ⟨rfl,?_⟩
  have hd:=legalArrow_destination S a t u z h
  have hdb:=h.2.2.2.1
  rw [h'.2.2.2.2] at hd
  unfold ordinaryJump at hd
  by_cases hh:u+z=u+w
  · omega
  · by_cases hh':u+z=u
    · simp [hh,hh'] at hd;omega
    · simp [hh,hh',hdb] at hd
def cutArrowCandidates (S:Finset ℤ) (x:ℤ):Finset ℤ:=S.biUnion fun z=>Finset.Icc (x-|z|) (x+|z|)
theorem crossing_source_candidate (S:Finset ℤ) (x u z:ℤ) (hz:z∈S) (h:jumpCurrent x u (u+z)≠0):
    u∈cutArrowCandidates S x:=by
  unfold cutArrowCandidates
  apply Finset.mem_biUnion.mpr;refine ⟨z,hz,?_⟩
  rw [Finset.mem_Icc]
  rw [jumpCurrent_crossing_sign] at h
  split_ifs at h with h1 h2
  · have hz':0≤z:=by omega
    rw [abs_of_nonneg hz'];omega
  · have hz':z≤0:=by omega
    rw [abs_of_nonpos hz'];omega
  · contradiction
def cutCrossingTimes (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x:ℤ) (T:NNReal):Set NNReal:=
  {t|0<t∧t≤T∧∃u z:ℤ,legalArrowAt S a t u z∧jumpCurrent x u (u+z)≠0}
theorem cutCrossingTimes_finiteAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀x:ℤ,∀T:NNReal,(cutCrossingTimes S a x T).Finite:=by
  filter_upwards [actualLabFiniteJumpsAE S hS ρ hρ hρ1 p hp,actualLabLocallyRegAE S hS ρ hρ hρ1 p hp] with a hf hr
  intro x T
  apply ((hf T).2 (cutArrowCandidates S x)).subset
  intro t ht
  obtain ⟨ht0,htT,u,z,hlegal,hcross⟩:=ht
  refine ⟨htT,u,crossing_source_candidate S x u z hlegal.1 hcross,?_⟩
  have hL:∃b:Bool,leftConstantAt (fun s=>actualLabOccupation S a s u) t b:=by
    obtain ⟨l,hl,b,hb⟩:=hr.2.2.1 u t ht0
    exact ⟨b,l,hl,hb⟩
  apply (localHasJump_iff_leftValue _ _ hL).mpr
  change actualLabOccupation S a t u≠labLeft S a t u
  rw [legalArrow_departure S a t u z hlegal,hlegal.2.2.1];decide
def currentAt (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (x:ℤ):ℤ:=
  if h:∃q:ℤ×ℤ,legalArrowAt S a t q.1 q.2 then
    jumpCurrent x (Classical.choose h).1 ((Classical.choose h).1+(Classical.choose h).2) else 0
theorem currentAt_legal (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (x u z:ℤ) (h:legalArrowAt S a t u z):
    currentAt S a t x=jumpCurrent x u (u+z):=by
  have hh:∃q:ℤ×ℤ,legalArrowAt S a t q.1 q.2:=⟨(u,z),h⟩
  unfold currentAt;rw [dif_pos hh]
  obtain ⟨h1,h2⟩:=legalArrow_unique S a t _ _ u z (Classical.choose_spec hh) h
  rw [h1,h2]
def actualNetCurrent (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x:ℤ) (T:NNReal):ℤ:=
  if h:(cutCrossingTimes S a x T).Finite then ∑t∈h.toFinset,currentAt S a t x else 0
theorem actualNetCurrent_initial (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x:ℤ):actualNetCurrent S a x 0=0:=by
  have he:cutCrossingTimes S a x 0=∅:=by
    ext t;simp [cutCrossingTimes];intro ht he;subst t;simp at ht
  unfold actualNetCurrent
  split_ifs with h
  · have he':h.toFinset=∅:=by ext t;simp [Set.Finite.mem_toFinset,he]
    simp [he']
  · rfl
#print axioms legalArrow_departure
#print axioms legalArrow_destination
#print axioms legalArrow_unique
#print axioms crossing_source_candidate
#print axioms cutCrossingTimes_finiteAE
#print axioms currentAt_legal
#print axioms actualNetCurrent_initial
end
end ASEP1D
