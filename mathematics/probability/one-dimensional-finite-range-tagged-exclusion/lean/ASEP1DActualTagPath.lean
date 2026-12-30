import ASEP1DGapScan
import ASEPFiniteRangeMarkedExactTagJump
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def tagPositionCount (S:Finset ℤ) (c:ASEPFiniteRangeCountRegister (embeddedSupport S)):ℤ:=
  ∑i:{z:Site//z∈embeddedSupport S},i.val.1*(c i:ℤ)
def tagPosition (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℤ:=
  tagPositionCount S (asepFiniteRangeMarkedCountRegularization (embeddedSupport S) a t)
def actualLabOccupation (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (x:ℤ):Bool:=
  labOccupation (tagPosition S a t) (envAt S a t) x
theorem tagPositionCount_increment (S:Finset ℤ) (c:ASEPFiniteRangeCountRegister (embeddedSupport S)) (i:{z:Site//z∈embeddedSupport S}):
    tagPositionCount S (asepFiniteRangeCountIncrement (embeddedSupport S) i.val c)=tagPositionCount S c+i.val.1:=by
  rw [asepFiniteRangeCountIncrementSubtype]
  unfold tagPositionCount
  classical
  have h:∀j:{z:Site//z∈embeddedSupport S},j.val.1*((Function.update c i (c i+1) j:ℕ):ℤ)=
       j.val.1*(c j:ℤ)+(if j=i then i.val.1 else 0):=by
    intro j
    by_cases he:j=i
    · subst j;simp;ring
    · simp [Function.update_of_ne he,he]
  simp_rw [h,Finset.sum_add_distrib]
  simp
theorem tagPosition_initial (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,tagPosition S a 0=0:=by
  unfold pathLaw
  filter_upwards [asepFiniteRangeMarkedCountInitialZeroAE (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp)] with a ha
  unfold tagPosition tagPositionCount
  rw [ha];simp
theorem positionAt_present (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):
    actualLabOccupation S a t (tagPosition S a t)=true:=by
  simp [actualLabOccupation,labOccupation,palmOccupation]
theorem actualTagJumpLabPhysical (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→
    ∃c:ASEPFiniteRangeCountRegister (embeddedSupport S),∃L:ActualPalmConfig,
      (∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedCountRegularization (embeddedSupport S) a v=c) ∧
      (∀x:Site,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a v x=L x) ∧
      (tagPosition S a t=tagPositionCount S c ∨
       ∃z∈S,z≠0 ∧ tagPosition S a t=tagPositionCount S c+z ∧
       ∀x:ℤ,actualLabOccupation S a t x=
         if x=tagPositionCount S c+z then true else if x=tagPositionCount S c then false else labOccupation (tagPositionCount S c) (lineConfig L) x):=by
  unfold pathLaw
  filter_upwards [asepFiniteRangeMarkedExactTagJumpAE (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp)] with a ha
  intro t ht
  obtain ⟨c,L,hc,hL,hj⟩:=ha t ht
  refine ⟨c,L,hc,hL,?_⟩
  rcases hj with he|⟨i,⟨hi,hg,he⟩,hu⟩
  · exact Or.inl (by unfold tagPosition;rw [he])
  · right
    obtain ⟨z,hz,hiz⟩:=Finset.mem_map.mp i.2
    have hiz':i.val=lineSite z:=hiz.symm
    have hn:z≠0:=fun h=>hS (h ▸ hz)
    refine ⟨z,hz,hn,?_,?_⟩
    · unfold tagPosition
      rw [hi,tagPositionCount_increment,hiz'];rfl
    · intro x
      have henv:=congrArg Prod.fst he
      change asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t=(asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (i.val,none) (L,c)).1 at henv
      rw [asepFiniteRangeMarkedArrowEnvironment,hiz'] at henv
      rw [hiz'] at hg
      unfold actualLabOccupation envAt
      rw [henv]
      have hpos:tagPosition S a t=tagPositionCount S c+z:=by unfold tagPosition;rw [hi,tagPositionCount_increment,hiz'];rfl
      rw [hpos]
      exact actualAcceptedTagLabUpdate (tagPositionCount S c) z hn L hg x
#print axioms tagPositionCount_increment
#print axioms tagPosition_initial
#print axioms positionAt_present
#print axioms actualTagJumpLabPhysical
end
end ASEP1D
