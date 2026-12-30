import ASEPFiniteRangePhysicalPaperCovarianceLiteral
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepJ1DistSmallTimeChange (x y:ASEPJ1Path)(e:ℝ)(he:0<e)(he1:e≤1)(h:dist x y<e):
    ∃l:ASEPJ1TimeChange,(∀t:ASEPBrownianInterval,|(l t:ℝ)-(t:ℝ)|<e)∧(∀k t,|x.eval k t-y.eval k (l t)|<e):=by
  change (asepJ1BoundedDistance x y).toReal<e at h
  have hb:asepJ1BoundedDistance x y≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have h0:asepJ1BoundedDistance x y<ENNReal.ofReal e:=by
    rw [←ENNReal.ofReal_toReal hb]
    exact ENNReal.ofReal_lt_ofReal_iff he |>.2 h
  have hr:asepJ1RawDistance x y<ENNReal.ofReal e:=by
    unfold asepJ1BoundedDistance at h0
    by_cases h':asepJ1RawDistance x y≤1
    · simpa [min_eq_right h'] using h0
    · rw [min_eq_left (le_of_not_ge h')] at h0
      exact (not_lt_of_ge (by simpa using ENNReal.ofReal_le_ofReal he1)) h0 |>.elim
  obtain ⟨l,hl⟩:∃l:ASEPJ1TimeChange,asepJ1Cost x y l<ENNReal.ofReal e:=iInf_lt_iff.mp hr
  refine ⟨l,?_,?_⟩
  · intro t
    apply (ENNReal.ofReal_lt_ofReal_iff he).mp
    exact ((le_iSup (fun t:ASEPBrownianInterval=>ENNReal.ofReal |(l t:ℝ)-(t:ℝ)|) t).trans (le_max_left _ _)).trans_lt hl
  · intro k t
    apply (ENNReal.ofReal_lt_ofReal_iff he).mp
    exact ((le_iSup_of_le k (le_iSup (fun t:ASEPBrownianInterval=>ENNReal.ofReal |x.eval k t-y.eval k (l t)|) t)).trans (le_max_right _ _)).trans_lt hl
theorem asepJ1UniformAtContinuous (y:ASEPJ1Path)(hy:∀k,Continuous (y.eval k))(e:ℝ)(he:0<e):
    ∃d>0,∀x:ASEPJ1Path,dist x y<d→∀k t,|x.eval k t-y.eval k t|<e:=by
  have hU:∀k,UniformContinuous (y.eval k):=fun k=>CompactSpace.uniformContinuous_of_continuous (hy k)
  obtain ⟨d0,hd0,H0⟩:=Metric.uniformContinuous_iff.mp (hU 0) (e/2) (by positivity)
  obtain ⟨d1,hd1,H1⟩:=Metric.uniformContinuous_iff.mp (hU 1) (e/2) (by positivity)
  let d:=min 1 (min (e/2) (min d0 d1))
  have hd:0<d:=lt_min (by norm_num) (lt_min (by positivity) (lt_min hd0 hd1))
  refine ⟨d,hd,?_⟩
  intro x hx k t
  obtain ⟨l,hl,hp⟩:=asepJ1DistSmallTimeChange x y d hd (min_le_left _ _) hx
  have ht:dist (l t) t<d:=by rw [Subtype.dist_eq,Real.dist_eq];exact hl t
  have hyt:|y.eval k (l t)-y.eval k t|<e/2:=by
    fin_cases k
    · exact H0 (ht.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    · exact H1 (ht.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hxt:=hp k t
  have hde:d≤e/2:=(min_le_right _ _).trans (min_le_left _ _)
  exact (abs_sub_le _ (y.eval k (l t)) _).trans_lt (by linarith)
def asepJ1TimeSubinterval (s:ASEPBrownianInterval)(x:ASEPJ1Path):ASEPJ1Path:=⟨fun k t=>x.eval k ⟨(s:ℝ)*(t:ℝ),⟨mul_nonneg s.property.1 t.property.1,mul_le_one₀ s.property.2 t.property.1 t.property.2⟩⟩⟩
theorem asepJ1TimeSubintervalContinuousAt (s:ASEPBrownianInterval)(y:ASEPJ1Path)(hy:∀k,Continuous (y.eval k)):
    ContinuousAt (asepJ1TimeSubinterval s) y:=by
  apply Metric.continuousAt_iff.mpr
  intro e he
  obtain ⟨d,hd,H⟩:=asepJ1UniformAtContinuous y hy (e/2) (by positivity)
  refine ⟨d,hd,?_⟩
  intro x hx
  have hx':dist x y<d:=hx
  have h:=asepJ1DistUniformControl (asepJ1TimeSubinterval s x) (asepJ1TimeSubinterval s y) (e/2) (by positivity)
    (fun k t=>(H x hx' k _).le)
  exact h.trans_lt (by linarith)
#print axioms asepJ1TimeSubintervalContinuousAt
#print axioms asepJ1DistSmallTimeChange
#print axioms asepJ1UniformAtContinuous
end
end ASEPTwoPin
