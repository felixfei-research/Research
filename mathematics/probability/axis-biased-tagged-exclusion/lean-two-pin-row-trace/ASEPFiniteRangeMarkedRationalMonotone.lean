import ASEPFiniteRangeMarkedRealTimeMonotone
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedRationalCountUpAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i):
    ∀ᵐ a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀q r:ℚ,actualPalmMarkedRatTime q≤actualPalmMarkedRatTime r→
        (asepFiniteRangeMarkedPathState D a (actualPalmMarkedRatTime q)).2≤(asepFiniteRangeMarkedPathState D a (actualPalmMarkedRatTime r)).2:=by
  rw [ae_all_iff]
  intro q;rw [ae_all_iff]
  intro r
  by_cases h:actualPalmMarkedRatTime q≤actualPalmMarkedRatTime r
  · filter_upwards [asepFiniteRangeMarkedRealTimeCountUpAE D ρ hρ hρ1 p hp _ _ h] with a ha
    exact fun _=>ha
  · exact ae_of_all _ fun _ hx=>False.elim (h hx)

def asepFiniteRangeMarkedRightCountSet (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal) (i:{z:Site // z∈D}):Set ℕ:=
  {n|∃q:ℚ,t<actualPalmMarkedRatTime q∧(asepFiniteRangeMarkedPathState D a (actualPalmMarkedRatTime q)).2 i=n}

theorem asepFiniteRangeMarkedRightCountSetNonempty (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal) (i:{z:Site // z∈D}):
    (asepFiniteRangeMarkedRightCountSet D a t i).Nonempty:=by
  obtain ⟨q,hq,_⟩:=actualPalmMarkedRatDense t (t+1) (by simp)
  exact ⟨_,q,hq,rfl⟩

def asepFiniteRangeMarkedRightCount (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal) (i:{z:Site // z∈D}):ℕ:=
  sInf (asepFiniteRangeMarkedRightCountSet D a t i)

theorem asepFiniteRangeMarkedRightCountAttained (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal) (i:{z:Site // z∈D}):
    ∃q:ℚ,t<actualPalmMarkedRatTime q∧(asepFiniteRangeMarkedPathState D a (actualPalmMarkedRatTime q)).2 i=asepFiniteRangeMarkedRightCount D a t i:=
  Nat.sInf_mem (asepFiniteRangeMarkedRightCountSetNonempty D a t i)

theorem asepFiniteRangeMarkedRightCountLe (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal) (i:{z:Site // z∈D})
    (q:ℚ) (hq:t<actualPalmMarkedRatTime q):
    asepFiniteRangeMarkedRightCount D a t i≤(asepFiniteRangeMarkedPathState D a (actualPalmMarkedRatTime q)).2 i:=
  Nat.sInf_le ⟨q,hq,rfl⟩

theorem asepFiniteRangeMarkedRightCountMono (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (i:{z:Site // z∈D}):
    Monotone (fun t=>asepFiniteRangeMarkedRightCount D a t i):=by
  intro s t hst
  obtain ⟨q,hq,he⟩:=asepFiniteRangeMarkedRightCountAttained D a t i
  change asepFiniteRangeMarkedRightCount D a s i≤asepFiniteRangeMarkedRightCount D a t i
  rw [←he]
  exact asepFiniteRangeMarkedRightCountLe D a s i q (lt_of_le_of_lt hst hq)

theorem asepFiniteRangeMarkedRightCountRightConstant (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (i:{z:Site // z∈D}) (t:NNReal):
    ∃u:NNReal,t<u∧∀v:NNReal,t≤v→v<u→asepFiniteRangeMarkedRightCount D a v i=asepFiniteRangeMarkedRightCount D a t i:=by
  obtain ⟨q,hq,he⟩:=asepFiniteRangeMarkedRightCountAttained D a t i
  refine ⟨actualPalmMarkedRatTime q,hq,fun v htv hv=>?_⟩
  apply le_antisymm
  · rw [←he]
    exact asepFiniteRangeMarkedRightCountLe D a v i q hv
  · exact asepFiniteRangeMarkedRightCountMono D a i htv

#print axioms asepFiniteRangeMarkedRationalCountUpAE
#print axioms asepFiniteRangeMarkedRightCountSetNonempty
#print axioms asepFiniteRangeMarkedRightCountAttained
#print axioms asepFiniteRangeMarkedRightCountLe
#print axioms asepFiniteRangeMarkedRightCountMono
#print axioms asepFiniteRangeMarkedRightCountRightConstant
end
end ASEPTwoPin
