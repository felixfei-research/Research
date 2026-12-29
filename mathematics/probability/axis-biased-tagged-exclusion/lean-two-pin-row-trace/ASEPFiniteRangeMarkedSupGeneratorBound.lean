import ASEPFiniteRangeMarkedCountRateObservable
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 300000

theorem asepFiniteRangeMarkedCountTruncNormTaylor (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (m:ℕ)
    (t:ℝ) (ht:0≤t) (hsmall:(16*(∑i∈D,p i))*t≤1/2):
    ‖asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedCountSup D (asepFiniteRangeMarkedCountTrunc D i m) m (asepFiniteRangeMarkedCountTruncBound D i m))-
      asepFiniteRangeMarkedCountSup D (asepFiniteRangeMarkedCountTrunc D i m) m (asepFiniteRangeMarkedCountTruncBound D i m)-
      (t:ℂ) • asepFiniteRangeMarkedCountRateSup D p i m‖≤
        2*(m:ℝ)*((16*(∑i∈D,p i))*t)^2:=by
  apply lp.norm_le_of_forall_le (by positivity)
  intro u
  change ‖(asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedCountSup D (asepFiniteRangeMarkedCountTrunc D i m) m (asepFiniteRangeMarkedCountTruncBound D i m))).1 u-
    asepFiniteRangeMarkedCountTrunc D i m u.2-(t:ℂ)*(asepFiniteRangeMarkedCountRateSup D p i m).1 u‖≤_
  rw [←asepFiniteRangeMarkedCountTruncGeneratorSup]
  exact asepFiniteRangeMarkedCountOnlySemigroupTaylorError D p hp _ m (asepFiniteRangeMarkedCountTruncBound D i m) t ht hsmall u

theorem asepFiniteRangeMarkedSmallSupportNormContinuityBound (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (hV:V.card≤2) (F:asepFiniteRangeMarkedSupClosure D) (hF:asepFiniteRangeMarkedSupport D V F.1)
    (t:ℝ) (ht:0≤t) (hsmall:(16*(∑i∈D,p i))*t≤1/2):
    ‖asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F-F‖≤
      (16*(∑i∈D,p i))*t*‖F‖+2*‖F‖*((16*(∑i∈D,p i))*t)^2:=by
  let C:=16*(∑i∈D,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  have hM:∀u,‖F.1 u‖≤‖F‖:=lp.norm_apply_le_norm (by simp) F.1
  have hB:0≤C*t*‖F‖+2*‖F‖*(C*t)^2:=by positivity
  apply lp.norm_le_of_forall_le hB
  intro u
  let E:=asepFiniteRangeMarkedBoundedEval D u
  have H:=(E.continuous.tendsto _).comp (asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht F)
  have H1:Tendsto (fun n:ℕ=>asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1 u-F.1 u) atTop (𝓝 ((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u-F.1 u)):=H.sub tendsto_const_nhds
  change ‖(asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u-F.1 u‖≤_
  apply le_of_tendsto H1.norm
  apply Eventually.of_forall
  intro n
  rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply D]
  let g:ℂ:=asepFiniteRangeMarkedLocalGeneratorLinear D p (asepFiniteRangeArrowSquareCutoff n) F.1 u
  have Hg:‖g‖≤C*‖F‖:=by
    have H:=asepFiniteRangeMarkedLocalGeneratorFactorialSup D p hp (asepFiniteRangeArrowSquareCutoff n) 1 1 V (by simpa using hV) F.1 hF ‖F‖ hM u
    change ‖g‖≤C*‖F‖
    simp [pow_one,Nat.factorial] at H
    unfold g C
    exact H.trans_eq (by change (8*(∑i∈D,p i))*2*‖F.1‖=(16*(∑i∈D,p i))*‖F.1‖; ring)
  have Htwo:=asepFiniteRangeMarkedSmallSupportPoissonTaylorError D p hp (asepFiniteRangeArrowSquareCutoff n) V hV F.1 hF ‖F‖ hM t ht hsmall u
  let z:=asepFiniteRangeMarkedArrowPoisson D p (asepFiniteRangeArrowSquareCutoff n) F.1 t u-F.1 u
  change ‖z‖≤_
  calc
    _≤‖z-(t:ℂ)*g‖+‖(t:ℂ)*g‖:=by simpa only [sub_add_cancel] using norm_add_le (z-(t:ℂ)*g) ((t:ℂ)*g)
    _≤2*‖F‖*(C*t)^2+t*(C*‖F‖):=by
      apply add_le_add Htwo
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left Hg ht
    _=_:=by ring

theorem asepFiniteRangeMarkedCountRateSupport (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (m:ℕ):
    asepFiniteRangeMarkedSupport D {squeezeSite (i.val)} (asepFiniteRangeMarkedCountRateSup D p i m).1:=by
  intro η ξ c h
  rw [asepFiniteRangeMarkedCountRateSupApply,asepFiniteRangeMarkedCountRateSupApply]
  change (if c i<m∧(!η (squeezeSite (i.val)))=true then (p i.val:ℂ) else 0)=
    (if c i<m∧(!ξ (squeezeSite (i.val)))=true then (p i.val:ℂ) else 0)
  rw [h _ (Finset.mem_singleton_self _)]

#print axioms asepFiniteRangeMarkedCountTruncNormTaylor
#print axioms asepFiniteRangeMarkedSmallSupportNormContinuityBound
#print axioms asepFiniteRangeMarkedCountRateSupport
end
end ASEPTwoPin
