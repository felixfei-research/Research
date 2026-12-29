import ASEPFiniteRangeMarkedSemigroupTimeContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 300000

def asepFiniteRangeMarkedCountTruncSup (D:Finset Site) (i:{z:Site // z∈D}) (m:ℕ):asepFiniteRangeMarkedSupClosure D:=
  asepFiniteRangeMarkedCountSup D (asepFiniteRangeMarkedCountTrunc D i m) m (asepFiniteRangeMarkedCountTruncBound D i m)

theorem asepFiniteRangeMarkedCountTruncSupport (D:Finset Site) (i:{z:Site // z∈D}) (m:ℕ):
    asepFiniteRangeMarkedSupport D ∅ (asepFiniteRangeMarkedCountTruncSup D i m).1:=fun _ _ _ _=>rfl

theorem asepFiniteRangeMarkedCountTruncTimeRightError (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (m:ℕ)
    (s t:ℝ) (hs:0≤s) (hst:s≤t) (hsmall:(16*(∑i∈D,p i))*(t-s)≤1/2):
    ‖asepFiniteRangeMarkedSupTime D p hp t (asepFiniteRangeMarkedCountTruncSup D i m)-
      asepFiniteRangeMarkedSupTime D p hp s (asepFiniteRangeMarkedCountTruncSup D i m)-
      ((t-s:ℝ):ℂ)•asepFiniteRangeMarkedSupTime D p hp s (asepFiniteRangeMarkedCountRateSup D p i m)‖≤
        2*(m:ℝ)*((16*(∑i∈D,p i))*(t-s))^2:=by
  let F:=asepFiniteRangeMarkedCountTruncSup D i m
  let G:=asepFiniteRangeMarkedCountRateSup D p i m
  have he:asepFiniteRangeMarkedSupTime D p hp t F-asepFiniteRangeMarkedSupTime D p hp s F-((t-s:ℝ):ℂ)•asepFiniteRangeMarkedSupTime D p hp s G=
    asepFiniteRangeMarkedSupTime D p hp s (asepFiniteRangeMarkedSupTime D p hp (t-s) F-F-((t-s:ℝ):ℂ)•G):=by
    rw [map_sub,map_sub,map_smul,←ContinuousLinearMap.mul_apply,←asepFiniteRangeMarkedSupTimeAdd D p hp s (t-s) hs (sub_nonneg.mpr hst)]
    rw [show s+(t-s)=t by ring]
  change ‖asepFiniteRangeMarkedSupTime D p hp t F-asepFiniteRangeMarkedSupTime D p hp s F-((t-s:ℝ):ℂ)•asepFiniteRangeMarkedSupTime D p hp s G‖≤_
  rw [he]
  apply (asepFiniteRangeMarkedSupTimeContract D p hp s _).trans
  rw [asepFiniteRangeMarkedSupTimeNonneg D p hp _ (sub_nonneg.mpr hst)]
  exact asepFiniteRangeMarkedCountTruncNormTaylor D p hp i m _ (sub_nonneg.mpr hst) hsmall

theorem asepFiniteRangeMarkedCountTruncRightDerivative (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (m:ℕ) (s:ℝ) (hs:0≤s):
    HasDerivWithinAt (fun t:ℝ=>asepFiniteRangeMarkedSupTime D p hp t (asepFiniteRangeMarkedCountTruncSup D i m))
      (asepFiniteRangeMarkedSupTime D p hp s (asepFiniteRangeMarkedCountRateSup D p i m)) (Ioi s) s:=by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let C:=16*(∑i∈D,p i)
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
  have H:=asepFiniteRangeMarkedCountTruncTimeRightError D p hp i m s t hs ht'.le hsmall
  rw [show 2*(m:ℝ)*((16*(∑i∈D,p i))*(t-s))^2=B*(t-s)^2 by dsimp [B,C];ring] at H
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht'.le)]
  change ‖asepFiniteRangeMarkedSupTime D p hp t (asepFiniteRangeMarkedCountTruncSup D i m)-asepFiniteRangeMarkedSupTime D p hp s (asepFiniteRangeMarkedCountTruncSup D i m)-((t-s:ℝ):ℂ)•asepFiniteRangeMarkedSupTime D p hp s (asepFiniteRangeMarkedCountRateSup D p i m)‖≤_
  apply H.trans
  have hd3:t-s<ε/(B+1):=hts'.trans_le (min_le_right _ _)
  have hmul:(t-s)*(B+1)<ε:=(lt_div_iff₀ (by positivity:0<B+1)).mp hd3
  calc
    _=(B*(t-s))*(t-s):=by ring
    _≤ε*(t-s):=mul_le_mul_of_nonneg_right (by nlinarith [sub_nonneg.mpr ht'.le]) (sub_nonneg.mpr ht'.le)

theorem asepFiniteRangeMarkedCountTruncDynkinSemigroup (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (m:ℕ)
    (s t:ℝ) (hs:0≤s) (hst:s≤t):
    (∫v in s..t,asepFiniteRangeMarkedSupTime D p hp v (asepFiniteRangeMarkedCountRateSup D p i m))=
      asepFiniteRangeMarkedSupTime D p hp t (asepFiniteRangeMarkedCountTruncSup D i m)-asepFiniteRangeMarkedSupTime D p hp s (asepFiniteRangeMarkedCountTruncSup D i m):=by
  have hF:=asepFiniteRangeMarkedSmallSupportTimeContinuousOn D p hp ∅ (by simp) (asepFiniteRangeMarkedCountTruncSup D i m) (asepFiniteRangeMarkedCountTruncSupport D i m)
  have hG:=asepFiniteRangeMarkedSmallSupportTimeContinuousOn D p hp {squeezeSite (i.val)} (by simp) (asepFiniteRangeMarkedCountRateSup D p i m) (asepFiniteRangeMarkedCountRateSupport D p i m)
  letI : CompleteSpace ↥(asepFiniteRangeMarkedSupClosure D) := by
    letI : IsClosed (↑(asepFiniteRangeMarkedSupClosure D) : Set (ASEPFiniteRangeMarkedBoundedObservable D)) := Submodule.isClosed_topologicalClosure (asepFiniteRangeMarkedSubmodule D)
    exact IsClosed.completeSpace_coe (s := (↑(asepFiniteRangeMarkedSupClosure D) : Set (ASEPFiniteRangeMarkedBoundedObservable D)))
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst
  · exact hF.mono (fun x hx=>hs.trans hx.1)
  · intro x hx
    exact asepFiniteRangeMarkedCountTruncRightDerivative D p hp i m x (hs.trans hx.1.le)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hG.mono (fun x hx=>hs.trans hx.1)

#print axioms asepFiniteRangeMarkedCountTruncSupport
#print axioms asepFiniteRangeMarkedCountTruncTimeRightError
#print axioms asepFiniteRangeMarkedCountTruncRightDerivative
#print axioms asepFiniteRangeMarkedCountTruncDynkinSemigroup
end
end ASEPTwoPin
