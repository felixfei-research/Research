import ASEP1DBulkMismatchDetection
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem bulkPathPhysicalAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀t:NNReal,0<t→∀c:ASEPFiniteRangeCountRegister D,∀L:ActualPalmConfig,
      (∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedCountRegularization D a v=c)→
      (∀x:Site,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedEnvRegularization D a v x=L x)→
      asepFiniteRangeMarkedCountRegularization D a t=c→
      ∀x:Site,asepFiniteRangeMarkedEnvRegularization D a t x≠L x→
        ∃b∈bulkCandidates D x,asepFiniteRangeMarkedEnvRegularization D a t=asepFiniteRangeArrowUpdate (b.1,some b.2) L:=by
  filter_upwards [bulkMismatch_noEventuallyAE D ρ hρ hρ1 p hp,asepFiniteRangeMarkedEnvRatVariationFiniteAE D ρ hρ hρ1 p hp] with a ha hf
  intro t ht c L hc hL hsame x hx
  by_contra! hbad
  have hw:∀b:{b:Site×Site//b∈bulkCandidates D x},∃y:Site,
      asepFiniteRangeMarkedEnvRegularization D a t y≠asepFiniteRangeArrowUpdate (b.val.1,some b.val.2) L y:=by
    intro b;by_contra! he
    exact hbad b.val b.2 (funext he)
  choose f hf' using hw
  let V:=Finset.univ.image f
  let W:Finset Site:=insert x (V∪(bulkCandidates D x).biUnion (fun b=>
    asepFiniteRangeArrowGateSupport (b.1,some b.2)∪(V∪V.image (asepFiniteRangeArrowPermutation (b.1,some b.2)))))
  obtain ⟨lc,hlc,hc'⟩:=hc
  obtain ⟨l,hl,hleft⟩:=finiteLeftWindow (fun v=>asepFiniteRangeMarkedEnvRegularization D a v) L t ht hL W
  obtain ⟨rc,hrc,hrC⟩:=asepFiniteRangeMarkedCountRegularizationRightConstant D a t
  obtain ⟨r,hr,hright⟩:=finiteRightWindow (fun v=>asepFiniteRangeMarkedEnvRegularization D a v) t
      (fun x=>asepFiniteRangeMarkedEnvRightLocallyConstant D a x t hf) (insert x V)
  let lo:=max lc l
  let hi:=min rc r
  obtain ⟨N,hN⟩:=exists_nat_gt t
  have H:∀v w:NNReal,lo<v→v<t→t≤w→w<hi→
      asepFiniteRangeMarkedJointRegularization D a w∈bulkMismatch D x V (asepFiniteRangeMarkedJointRegularization D a v):=by
    intro v w hv hvt htw hw
    have hvC:=hc' v ((le_max_left _ _).trans_lt hv) hvt
    have hwC:=hrC w htw (hw.trans_le (min_le_left _ _))
    have hvL:=hleft v ((le_max_right _ _).trans_lt hv) hvt
    have hwR:=hright w htw (hw.trans_le (min_le_right _ _))
    change asepFiniteRangeMarkedCountRegularization D a w=asepFiniteRangeMarkedCountRegularization D a v ∧
      asepFiniteRangeMarkedEnvRegularization D a w x≠asepFiniteRangeMarkedEnvRegularization D a v x∧ _
    refine ⟨hwC.trans (hsame.trans hvC.symm),?_,?_⟩
    · rw [hwR x (Finset.mem_insert_self _ _),hvL x (Finset.mem_insert_self _ _)]
      exact hx
    · intro b hb
      let y:=f ⟨b,hb⟩
      have hy:y∈V:=Finset.mem_image.mpr ⟨⟨b,hb⟩,Finset.mem_univ _,rfl⟩
      refine ⟨y,hy,?_⟩
      have hlocal:=arrowUpdate_window_congr (b.1,some b.2) (asepFiniteRangeMarkedEnvRegularization D a v) L V
        (fun z hz=>hvL z (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,hb,hz⟩)))) y hy
      change asepFiniteRangeMarkedEnvRegularization D a w y≠asepFiniteRangeArrowUpdate (b.1,some b.2) (asepFiniteRangeMarkedEnvRegularization D a v) y
      rw [hwR y (Finset.mem_insert_of_mem hy),hlocal]
      exact hf' ⟨b,hb⟩
  obtain ⟨M,hM⟩:=bulkMismatch_detected D a N t lo hi ht hN.le (max_lt hlc hl) (lt_min hrc hr) x V H
  exact ha N M x V hM
theorem bulkPathPhysicalGateAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀t:NNReal,0<t→∃c:ASEPFiniteRangeCountRegister D,∃L:ActualPalmConfig,
      (∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedCountRegularization D a v=c)∧
      (∀x:Site,∃l:NNReal,l<t∧∀v:NNReal,l<v→v<t→asepFiniteRangeMarkedEnvRegularization D a v x=L x)∧
      (asepFiniteRangeMarkedCountRegularization D a t=c→
        (asepFiniteRangeMarkedEnvRegularization D a t=L∨
          ∃z∈D,∃a0:Site,asepFiniteRangeArrowGate (z,some a0) L=true∧
             asepFiniteRangeMarkedEnvRegularization D a t=asepFiniteRangeArrowUpdate (z,some a0) L)):=by
  filter_upwards [bulkPathPhysicalAE D ρ hρ hρ1 p hp,asepFiniteRangeMarkedExactTagJumpAE D ρ hρ hρ1 p hp] with a ha hj
  intro t ht
  obtain ⟨c,L,hc,hL,_⟩:=hj t ht
  refine ⟨c,L,hc,hL,fun hsame=>?_⟩
  by_cases he:asepFiniteRangeMarkedEnvRegularization D a t=L
  · exact Or.inl he
  · right
    have hx:∃x,asepFiniteRangeMarkedEnvRegularization D a t x≠L x:=by by_contra! hh;exact he (funext hh)
    obtain ⟨x,hx⟩:=hx
    obtain ⟨⟨z,a0⟩,hb,hb'⟩:=ha t ht c L hc hL hsame x hx
    obtain ⟨z',hz',hz''⟩:=Finset.mem_biUnion.mp hb
    have hz:z=z':=by
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hz''
      rcases hz'' with h|h <;> exact h.1
    subst z'
    refine ⟨z,hz',a0,?_,hb'⟩
    by_contra! hg
    exact he (hb'.trans (by simp [asepFiniteRangeArrowUpdate,hg]))
#print axioms bulkPathPhysicalAE
#print axioms bulkPathPhysicalGateAE
end
end ASEP1D
