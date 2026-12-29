import ASEPActualPalmMarkedRealTimeMonotone
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedRatTime (q:ℚ):NNReal:=(q:ℝ).toNNReal

theorem actualPalmMarkedRatDense (s t:NNReal) (hst:s<t):
    ∃q:ℚ,s<actualPalmMarkedRatTime q∧actualPalmMarkedRatTime q<t:=by
  obtain ⟨q,hq,hq'⟩:=exists_rat_btwn (show (s:ℝ)<(t:ℝ) by exact_mod_cast hst)
  have hq0:0≤(q:ℝ):=le_trans s.2 hq.le
  refine ⟨q,?_,?_⟩
  · change s<(q:ℝ).toNNReal
    rw [Real.toNNReal_of_nonneg hq0]
    exact hq
  · change (q:ℝ).toNNReal<t
    rw [Real.toNNReal_of_nonneg hq0]
    exact hq'

theorem actualPalmMarkedRationalCountUpAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i):
    ∀ᵐ a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      ∀q r:ℚ,actualPalmMarkedRatTime q≤actualPalmMarkedRatTime r→
        (actualPalmMarkedPathState a (actualPalmMarkedRatTime q)).2≤(actualPalmMarkedPathState a (actualPalmMarkedRatTime r)).2:=by
  rw [ae_all_iff]
  intro q;rw [ae_all_iff]
  intro r
  by_cases h:actualPalmMarkedRatTime q≤actualPalmMarkedRatTime r
  · filter_upwards [actualPalmMarkedRealTimeCountUpAE ρ hρ hρ1 p hp _ _ h] with a ha
    exact fun _=>ha
  · exact ae_of_all _ fun _ hx=>False.elim (h hx)

def actualPalmMarkedRightCountSet (a:ActualPalmMarkedRealTimePath) (t:NNReal) (i:Fin 4):Set ℕ:=
  {n|∃q:ℚ,t<actualPalmMarkedRatTime q∧(actualPalmMarkedPathState a (actualPalmMarkedRatTime q)).2 i=n}

theorem actualPalmMarkedRightCountSetNonempty (a:ActualPalmMarkedRealTimePath) (t:NNReal) (i:Fin 4):
    (actualPalmMarkedRightCountSet a t i).Nonempty:=by
  obtain ⟨q,hq,_⟩:=actualPalmMarkedRatDense t (t+1) (by simp)
  exact ⟨_,q,hq,rfl⟩

def actualPalmMarkedRightCount (a:ActualPalmMarkedRealTimePath) (t:NNReal) (i:Fin 4):ℕ:=
  sInf (actualPalmMarkedRightCountSet a t i)

theorem actualPalmMarkedRightCountAttained (a:ActualPalmMarkedRealTimePath) (t:NNReal) (i:Fin 4):
    ∃q:ℚ,t<actualPalmMarkedRatTime q∧(actualPalmMarkedPathState a (actualPalmMarkedRatTime q)).2 i=actualPalmMarkedRightCount a t i:=
  Nat.sInf_mem (actualPalmMarkedRightCountSetNonempty a t i)

theorem actualPalmMarkedRightCountLe (a:ActualPalmMarkedRealTimePath) (t:NNReal) (i:Fin 4)
    (q:ℚ) (hq:t<actualPalmMarkedRatTime q):
    actualPalmMarkedRightCount a t i≤(actualPalmMarkedPathState a (actualPalmMarkedRatTime q)).2 i:=
  Nat.sInf_le ⟨q,hq,rfl⟩

theorem actualPalmMarkedRightCountMono (a:ActualPalmMarkedRealTimePath) (i:Fin 4):
    Monotone (fun t=>actualPalmMarkedRightCount a t i):=by
  intro s t hst
  obtain ⟨q,hq,he⟩:=actualPalmMarkedRightCountAttained a t i
  change actualPalmMarkedRightCount a s i≤actualPalmMarkedRightCount a t i
  rw [←he]
  exact actualPalmMarkedRightCountLe a s i q (lt_of_le_of_lt hst hq)

theorem actualPalmMarkedRightCountRightConstant (a:ActualPalmMarkedRealTimePath) (i:Fin 4) (t:NNReal):
    ∃u:NNReal,t<u∧∀v:NNReal,t≤v→v<u→actualPalmMarkedRightCount a v i=actualPalmMarkedRightCount a t i:=by
  obtain ⟨q,hq,he⟩:=actualPalmMarkedRightCountAttained a t i
  refine ⟨actualPalmMarkedRatTime q,hq,fun v htv hv=>?_⟩
  apply le_antisymm
  · rw [←he]
    exact actualPalmMarkedRightCountLe a v i q hv
  · exact actualPalmMarkedRightCountMono a i htv

#print axioms actualPalmMarkedRatDense
#print axioms actualPalmMarkedRationalCountUpAE
#print axioms actualPalmMarkedRightCountSetNonempty
#print axioms actualPalmMarkedRightCountAttained
#print axioms actualPalmMarkedRightCountLe
#print axioms actualPalmMarkedRightCountMono
#print axioms actualPalmMarkedRightCountRightConstant
end
end ASEPTwoPin
