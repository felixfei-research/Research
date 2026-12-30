import ASEP1DBulkPathPhysical
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem tagGate_labLegal (X z:ℤ) (hz:z≠0) (η:Site→Bool) (hg:asepFiniteRangeArrowGate (lineSite z,none) η=true):
    labOccupation X (lineConfig η) X=true ∧ labOccupation X (lineConfig η) (X+z)=false:=by
  rw [tag_gate_line] at hg
  have he:lineConfig η (squeeze z)=false:=by cases h:lineConfig η (squeeze z) <;> simp_all
  simp [labOccupation,palmOccupation,hz,he]
theorem bulkGate_labLegal (X z a:ℤ) (η:Site→Bool) (hg:asepFiniteRangeArrowGate (lineSite z,some (lineSite a)) η=true):
    a≠0 ∧ a+z≠0 ∧ labOccupation X (lineConfig η) (X+a)=true ∧ labOccupation X (lineConfig η) (X+a+z)=false:=by
  rw [bulkGate_line] at hg
  obtain ⟨ha,haz,h1,h2⟩:=bulkGate_true z a (lineConfig η) hg
  refine ⟨ha,haz,?_,?_⟩
  · simp [labOccupation,palmOccupation,ha,h1]
  · have he:X+a+z-X=a+z:=by omega
    simp [labOccupation,palmOccupation,he,haz,h2]
theorem actualLabLeft (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)
    (c:ASEPFiniteRangeCountRegister (embeddedSupport S)) (L:ActualPalmConfig)
    (hc:∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedCountRegularization (embeddedSupport S) a v=c)
    (hL:∀x:Site,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a v x=L x):
    (∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→tagPosition S a v=tagPositionCount S c)∧
    (∀x:ℤ,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→actualLabOccupation S a v x=labOccupation (tagPositionCount S c) (lineConfig L) x):=by
  obtain ⟨l,hl,hc'⟩:=hc
  have hpos:∀v:NNReal,l<v→v<t→tagPosition S a v=tagPositionCount S c:=by
    intro v hv hvt;unfold tagPosition;rw [hc' v hv hvt]
  refine ⟨⟨l,hl,hpos⟩,fun x=>?_⟩
  let y:=lineSite (squeeze (x-tagPositionCount S c))
  obtain ⟨l',hl',hL'⟩:=hL y
  refine ⟨max l l',max_lt hl hl',fun v hv hvt=>?_⟩
  unfold actualLabOccupation labOccupation palmOccupation envAt
  rw [hpos v ((le_max_left _ _).trans_lt hv) hvt]
  split_ifs
  · rfl
  · exact hL' v ((le_max_right _ _).trans_lt hv) hvt
theorem actualLabAllJumpPhysical (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,0<t→∃X:ℤ,∃ζ:ℤ→Bool,
      (∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→tagPosition S a v=X)∧
      (∀x:ℤ,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→actualLabOccupation S a v x=ζ x)∧
      ((tagPosition S a t=X∧actualLabOccupation S a t=ζ)∨
       ∃z∈S,∃x:ℤ,z≠0∧ζ x=true∧ζ (x+z)=false∧
         actualLabOccupation S a t=ordinaryJump ζ x (x+z)∧
         tagPosition S a t=(if X=x then x+z else X)):=by
  unfold pathLaw
  filter_upwards [asepFiniteRangeMarkedExactTagJumpAE (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp),
      bulkPathPhysicalAE (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp)] with a hj hb
  intro t ht
  obtain ⟨c,L,hc,hL,hjump⟩:=hj t ht
  let X:=tagPositionCount S c
  let ζ:=labOccupation X (lineConfig L)
  obtain ⟨hleft,hleft'⟩:=actualLabLeft S a t c L hc hL
  refine ⟨X,ζ,hleft,hleft',?_⟩
  rcases hjump with he|⟨i,⟨hi,hg,hjoint⟩,hu⟩
  · have hpos:tagPosition S a t=X:=by unfold tagPosition X;rw [he]
    by_cases he':actualLabOccupation S a t=ζ
    · exact Or.inl ⟨hpos,he'⟩
    · right
      have hneq:asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t≠L:=by
        intro h;apply he';unfold actualLabOccupation envAt ζ;rw [hpos,h]
      obtain ⟨x,hx⟩:∃x,asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t x≠L x:=by
        by_contra! h;exact hneq (funext h)
      obtain ⟨⟨z,a0⟩,hcan,hu'⟩:=hb t ht c L hc hL he x hx
      obtain ⟨z',hz',hz''⟩:=Finset.mem_biUnion.mp hcan
      have hz:z=z':=by
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hz''
        rcases hz'' with h|h <;> exact h.1
      subst z'
      obtain ⟨d,hd,hd'⟩:=Finset.mem_map.mp hz'
      have hdz:z=lineSite d:=hd'.symm
      subst z
      change asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t=asepFiniteRangeArrowUpdate (lineSite d,some a0) L at hu'
      have hn:d≠0:=fun he=>hS (he▸hd)
      have hg':asepFiniteRangeArrowGate (lineSite d,some a0) L=true:=by
        by_contra! hg';exact hneq (hu'.trans (by simp [asepFiniteRangeArrowUpdate,hg']))
      rcases a0 with ⟨u,v⟩
      by_cases hv:v=0
      · subst v
        have hlegal:=bulkGate_labLegal X d u L hg'
        refine ⟨d,hd,X+u,hn,hlegal.2.2.1,hlegal.2.2.2,?_,?_⟩
        · funext x
          unfold actualLabOccupation envAt ζ ordinaryJump
          rw [hpos,hu']
          change labOccupation X (lineConfig (asepFiniteRangeArrowUpdate (lineSite d,some (lineSite u)) L)) x=_
          rw [actualAcceptedBulkLabUpdate X d u x hn L hg']
          split_ifs <;> simp_all <;> omega
        · rw [hpos,if_neg];omega
      · exfalso;apply he';unfold actualLabOccupation envAt ζ;rw [hpos,hu',bulk_update_offline d u v hv L]
  · right
    obtain ⟨d,hd,hd'⟩:=Finset.mem_map.mp i.2
    have hiz:i.val=lineSite d:=hd'.symm
    have hn:d≠0:=fun he=>hS (he▸hd)
    have hpos:tagPosition S a t=X+d:=by unfold tagPosition X;rw [hi,tagPositionCount_increment,hiz];rfl
    have henv:=congrArg Prod.fst hjoint
    change asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a t=(asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (i.val,none) (L,c)).1 at henv
    rw [asepFiniteRangeMarkedArrowEnvironment,hiz] at henv
    rw [hiz] at hg
    obtain ⟨h0,h1⟩:=tagGate_labLegal X d hn L hg
    refine ⟨d,hd,X,hn,h0,h1,?_,by simp [hpos]⟩
    funext x
    unfold actualLabOccupation envAt ζ ordinaryJump
    rw [hpos,henv]
    exact actualAcceptedTagLabUpdate X d hn L hg x
#print axioms tagGate_labLegal
#print axioms bulkGate_labLegal
#print axioms actualLabLeft
#print axioms actualLabAllJumpPhysical
end
end ASEP1D
