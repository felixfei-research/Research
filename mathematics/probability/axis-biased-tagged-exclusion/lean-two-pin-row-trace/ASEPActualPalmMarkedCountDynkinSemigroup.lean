import ASEPActualPalmMarkedSemigroupTimeContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 300000

def actualPalmMarkedCountTruncSup (i:Fin 4) (m:ℕ):actualPalmMarkedSupClosure:=
  actualPalmMarkedCountSup (actualPalmMarkedCountTrunc i m) m (actualPalmMarkedCountTruncBound i m)

theorem actualPalmMarkedCountTruncSupport (i:Fin 4) (m:ℕ):
    actualPalmMarkedSupport ∅ (actualPalmMarkedCountTruncSup i m).1:=fun _ _ _ _=>rfl

theorem actualPalmMarkedCountTruncTimeRightError (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (m:ℕ)
    (s t:ℝ) (hs:0≤s) (hst:s≤t) (hsmall:(8*(∑i:Fin 4,p i))*(t-s)≤1/2):
    ‖actualPalmMarkedSupTime p hp t (actualPalmMarkedCountTruncSup i m)-
      actualPalmMarkedSupTime p hp s (actualPalmMarkedCountTruncSup i m)-
      ((t-s:ℝ):ℂ)•actualPalmMarkedSupTime p hp s (actualPalmMarkedCountRateSup p i m)‖≤
        2*(m:ℝ)*((8*(∑i:Fin 4,p i))*(t-s))^2:=by
  let F:=actualPalmMarkedCountTruncSup i m
  let G:=actualPalmMarkedCountRateSup p i m
  have he:actualPalmMarkedSupTime p hp t F-actualPalmMarkedSupTime p hp s F-((t-s:ℝ):ℂ)•actualPalmMarkedSupTime p hp s G=
    actualPalmMarkedSupTime p hp s (actualPalmMarkedSupTime p hp (t-s) F-F-((t-s:ℝ):ℂ)•G):=by
    rw [map_sub,map_sub,map_smul,←ContinuousLinearMap.mul_apply,←actualPalmMarkedSupTimeAdd p hp s (t-s) hs (sub_nonneg.mpr hst)]
    rw [show s+(t-s)=t by ring]
  change ‖actualPalmMarkedSupTime p hp t F-actualPalmMarkedSupTime p hp s F-((t-s:ℝ):ℂ)•actualPalmMarkedSupTime p hp s G‖≤_
  rw [he]
  apply (actualPalmMarkedSupTimeContract p hp s _).trans
  rw [actualPalmMarkedSupTimeNonneg p hp _ (sub_nonneg.mpr hst)]
  exact actualPalmMarkedCountTruncNormTaylor p hp i m _ (sub_nonneg.mpr hst) hsmall

theorem actualPalmMarkedCountTruncRightDerivative (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (m:ℕ) (s:ℝ) (hs:0≤s):
    HasDerivWithinAt (fun t:ℝ=>actualPalmMarkedSupTime p hp t (actualPalmMarkedCountTruncSup i m))
      (actualPalmMarkedSupTime p hp s (actualPalmMarkedCountRateSup p i m)) (Ioi s) s:=by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let C:=8*(∑i:Fin 4,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  let B:=2*(m:ℝ)*C^2
  have hB:0≤B:=by positivity
  let δ:=min (1/(2*(C+1))) (ε/(B+1))
  have hδ:0<δ:=lt_min (by positivity) (by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show s<s+δ by linarith))] with t ht hts
  have ht':s<t:=ht
  have hts':t-s<δ:=by exact sub_lt_iff_lt_add.mpr (by simpa [add_comm] using hts)
  have hsmall:C*(t-s)≤1/2:=by
    have H:t-s<1/(2*(C+1)):=hts'.trans_le (min_le_left _ _)
    have H':(t-s)*(2*(C+1))<1:=(lt_div_iff₀ (by positivity:0<2*(C+1))).mp H
    nlinarith [sub_nonneg.mpr ht'.le]
  have H:=actualPalmMarkedCountTruncTimeRightError p hp i m s t hs ht'.le hsmall
  rw [show 2*(m:ℝ)*((8*(∑i:Fin 4,p i))*(t-s))^2=B*(t-s)^2 by dsimp [B,C];ring] at H
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht'.le)]
  change ‖actualPalmMarkedSupTime p hp t (actualPalmMarkedCountTruncSup i m)-actualPalmMarkedSupTime p hp s (actualPalmMarkedCountTruncSup i m)-((t-s:ℝ):ℂ)•actualPalmMarkedSupTime p hp s (actualPalmMarkedCountRateSup p i m)‖≤_
  apply H.trans
  have hd3:t-s<ε/(B+1):=hts'.trans_le (min_le_right _ _)
  have hmul:(t-s)*(B+1)<ε:=(lt_div_iff₀ (by positivity:0<B+1)).mp hd3
  calc
    _=(B*(t-s))*(t-s):=by ring
    _≤ε*(t-s):=mul_le_mul_of_nonneg_right (by nlinarith [sub_nonneg.mpr ht'.le]) (sub_nonneg.mpr ht'.le)

theorem actualPalmMarkedCountTruncDynkinSemigroup (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (m:ℕ)
    (s t:ℝ) (hs:0≤s) (hst:s≤t):
    (∫v in s..t,actualPalmMarkedSupTime p hp v (actualPalmMarkedCountRateSup p i m))=
      actualPalmMarkedSupTime p hp t (actualPalmMarkedCountTruncSup i m)-actualPalmMarkedSupTime p hp s (actualPalmMarkedCountTruncSup i m):=by
  have hF:=actualPalmMarkedSmallSupportTimeContinuousOn p hp ∅ (by simp) (actualPalmMarkedCountTruncSup i m) (actualPalmMarkedCountTruncSupport i m)
  have hG:=actualPalmMarkedSmallSupportTimeContinuousOn p hp {squeezeSite (actualPalmDirection (actualNearestTagKind i))} (by simp) (actualPalmMarkedCountRateSup p i m) (actualPalmMarkedCountRateSupport p i m)
  letI : CompleteSpace ↥actualPalmMarkedSupClosure := by
    letI : IsClosed (↑actualPalmMarkedSupClosure : Set ActualPalmMarkedBoundedObservable) := Submodule.isClosed_topologicalClosure actualPalmMarkedSubmodule
    exact IsClosed.completeSpace_coe (s := (↑actualPalmMarkedSupClosure : Set ActualPalmMarkedBoundedObservable))
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst
  · exact hF.mono (fun x hx=>hs.trans hx.1)
  · intro x hx
    exact actualPalmMarkedCountTruncRightDerivative p hp i m x (hs.trans hx.1.le)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hG.mono (fun x hx=>hs.trans hx.1)

#print axioms actualPalmMarkedCountTruncSupport
#print axioms actualPalmMarkedCountTruncTimeRightError
#print axioms actualPalmMarkedCountTruncRightDerivative
#print axioms actualPalmMarkedCountTruncDynkinSemigroup
end
end ASEPTwoPin
