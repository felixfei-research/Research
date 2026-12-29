import ASEPFiniteRangeMarkedSupGeneratorBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 300000

def asepFiniteRangeMarkedSupTime (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ):(asepFiniteRangeMarkedSupClosure D)→L[ℂ](asepFiniteRangeMarkedSupClosure D):=
  asepFiniteRangeMarkedInfiniteSupSemigroup D p hp (max 0 t) (le_max_left _ _)

theorem asepFiniteRangeMarkedSupTimeNonneg (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t):
    asepFiniteRangeMarkedSupTime D p hp t=asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht:=by
  unfold asepFiniteRangeMarkedSupTime
  simp only [max_eq_right ht]

theorem asepFiniteRangeMarkedSupTimeAdd (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (s t:ℝ) (hs:0≤s) (ht:0≤t):
    asepFiniteRangeMarkedSupTime D p hp (s+t)=asepFiniteRangeMarkedSupTime D p hp s*asepFiniteRangeMarkedSupTime D p hp t:=by
  rw [asepFiniteRangeMarkedSupTimeNonneg D p hp _ (add_nonneg hs ht),asepFiniteRangeMarkedSupTimeNonneg D p hp _ hs,asepFiniteRangeMarkedSupTimeNonneg D p hp _ ht]
  exact asepFiniteRangeMarkedInfiniteSupSemigroupAdd D p hp s t hs ht

theorem asepFiniteRangeMarkedSupTimeContract (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (F:asepFiniteRangeMarkedSupClosure D):
    ‖asepFiniteRangeMarkedSupTime D p hp t F‖≤‖F‖:=
  asepFiniteRangeMarkedInfiniteSupStepContract D p hp (max 0 t) (le_max_left _ _) F

theorem asepFiniteRangeMarkedSupTimeForwardDiff (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (F:asepFiniteRangeMarkedSupClosure D)
    (s t:ℝ) (hs:0≤s) (hst:s≤t):
    ‖asepFiniteRangeMarkedSupTime D p hp t F-asepFiniteRangeMarkedSupTime D p hp s F‖≤
      ‖asepFiniteRangeMarkedSupTime D p hp (t-s) F-F‖:=by
  have he:asepFiniteRangeMarkedSupTime D p hp t F-asepFiniteRangeMarkedSupTime D p hp s F=
    asepFiniteRangeMarkedSupTime D p hp s (asepFiniteRangeMarkedSupTime D p hp (t-s) F-F):=by
    rw [map_sub,←ContinuousLinearMap.mul_apply,←asepFiniteRangeMarkedSupTimeAdd D p hp s (t-s) hs (sub_nonneg.mpr hst)]
    rw [show s+(t-s)=t by ring]
  rw [he]
  exact asepFiniteRangeMarkedSupTimeContract D p hp s _

theorem asepFiniteRangeMarkedSmallSupportTimeDiffBound (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (hV:V.card≤2) (F:asepFiniteRangeMarkedSupClosure D) (hF:asepFiniteRangeMarkedSupport D V F.1)
    (s t:ℝ) (hs:0≤s) (ht:0≤t) (hsmall:(16*(∑i∈D,p i))*|t-s|≤1/2):
    ‖asepFiniteRangeMarkedSupTime D p hp t F-asepFiniteRangeMarkedSupTime D p hp s F‖≤
      (16*(∑i∈D,p i))*|t-s| *‖F‖+2*‖F‖*((16*(∑i∈D,p i))*|t-s|)^2:=by
  by_cases h:s≤t
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at *
    apply (asepFiniteRangeMarkedSupTimeForwardDiff D p hp F s t hs h).trans
    rw [asepFiniteRangeMarkedSupTimeNonneg D p hp _ (sub_nonneg.mpr h)]
    exact asepFiniteRangeMarkedSmallSupportNormContinuityBound D p hp V hV F hF _ (sub_nonneg.mpr h) hsmall
  · have h':t≤s:=le_of_not_ge h
    rw [abs_of_nonpos (sub_nonpos.mpr h'),neg_sub] at *
    rw [norm_sub_rev]
    apply (asepFiniteRangeMarkedSupTimeForwardDiff D p hp F t s ht h').trans
    rw [asepFiniteRangeMarkedSupTimeNonneg D p hp _ (sub_nonneg.mpr h')]
    exact asepFiniteRangeMarkedSmallSupportNormContinuityBound D p hp V hV F hF _ (sub_nonneg.mpr h') hsmall

theorem asepFiniteRangeMarkedSmallSupportTimeContinuousOn (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (hV:V.card≤2) (F:asepFiniteRangeMarkedSupClosure D) (hF:asepFiniteRangeMarkedSupport D V F.1):
    ContinuousOn (fun t:ℝ=>asepFiniteRangeMarkedSupTime D p hp t F) (Ici 0):=by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let C:=16*(∑i∈D,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  let B:=C*‖F‖+2*‖F‖*C^2
  have hB:0≤B:=by positivity
  let δ:=min 1 (min (1/(2*(C+1))) (ε/(B+1)))
  have hδ:0<δ:=lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨δ,hδ,fun s hs hdist=>?_⟩
  rw [dist_eq_norm,Real.norm_eq_abs] at hdist
  rw [dist_eq_norm]
  have ht0:0≤t:=ht
  have hs0:0≤s:=hs
  have hd1:|s-t|≤1:=(hdist.trans_le (min_le_left _ _)).le
  have hd2:|s-t|<1/(2*(C+1)):=hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd3:|s-t|<ε/(B+1):=hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall:C*|s-t|≤1/2:=by
    have H:|s-t| *(2*(C+1))<1:=(lt_div_iff₀ (by positivity:0<2*(C+1))).mp hd2
    nlinarith [abs_nonneg (s-t)]
  have H:=asepFiniteRangeMarkedSmallSupportTimeDiffBound D p hp V hV F hF t s ht0 hs0 hsmall
  change ‖asepFiniteRangeMarkedSupTime D p hp s F-asepFiniteRangeMarkedSupTime D p hp t F‖≤C*|s-t| *‖F‖+2*‖F‖*(C*|s-t|)^2 at H
  apply lt_of_le_of_lt H
  have hmul:|s-t| *(B+1)<ε:=(lt_div_iff₀ (by positivity:0<B+1)).mp hd3
  have hd2':|s-t|^2≤|s-t|:=by nlinarith [abs_nonneg (s-t)]
  have H2:=mul_le_mul_of_nonneg_left hd2' (show 0≤2*‖F‖*C^2 by positivity)
  unfold B at hmul
  nlinarith [abs_nonneg (s-t)]

#print axioms asepFiniteRangeMarkedSupTimeNonneg
#print axioms asepFiniteRangeMarkedSupTimeAdd
#print axioms asepFiniteRangeMarkedSupTimeContract
#print axioms asepFiniteRangeMarkedSupTimeForwardDiff
#print axioms asepFiniteRangeMarkedSmallSupportTimeDiffBound
#print axioms asepFiniteRangeMarkedSmallSupportTimeContinuousOn
end
end ASEPTwoPin
