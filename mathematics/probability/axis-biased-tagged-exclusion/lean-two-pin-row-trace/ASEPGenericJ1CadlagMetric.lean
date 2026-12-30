import ASEPFiniteRangeGeneratingSupportUnconditionalPhysicalJ1Weak
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepJ1RightContinuous (x:ASEPJ1Path):Prop:=∀k t,ContinuousWithinAt (x.eval k) (Set.Ici t) t
def asepJ1Cadlag (x:ASEPJ1Path):Prop:=asepJ1RightContinuous x∧∀k t,∃u:ℝ,Tendsto (x.eval k) (𝓝[Set.Iio t] t) (𝓝 u)
theorem asepJ1DistZeroTimeChange (x y:ASEPJ1Path)(h:dist x y=0)(e:ℝ)(he:0<e):
    ∃l:ASEPJ1TimeChange,(∀t:ASEPBrownianInterval,|(l t:ℝ)-(t:ℝ)|<e)∧(∀k t,|x.eval k t-y.eval k (l t)|<e):=by
  change (asepJ1BoundedDistance x y).toReal=0 at h
  have hb:asepJ1BoundedDistance x y≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have h0:asepJ1BoundedDistance x y=0:=by rw [←ENNReal.ofReal_toReal hb,h,ENNReal.ofReal_zero]
  have hraw:asepJ1RawDistance x y=0:=by
    unfold asepJ1BoundedDistance at h0
    by_cases h':asepJ1RawDistance x y≤1
    · simpa [min_eq_right h'] using h0
    · rw [min_eq_left (le_of_not_ge h')] at h0
      norm_num at h0
  obtain ⟨l,hl⟩:∃l:ASEPJ1TimeChange,asepJ1Cost x y l<ENNReal.ofReal e:=iInf_lt_iff.mp (show asepJ1RawDistance x y<ENNReal.ofReal e by rw [hraw];exact ENNReal.ofReal_pos.mpr he)
  refine ⟨l,?_,?_⟩
  · intro t
    apply (ENNReal.ofReal_lt_ofReal_iff he).mp
    exact ((le_iSup (fun t:ASEPBrownianInterval=>ENNReal.ofReal |(l t:ℝ)-(t:ℝ)|) t).trans (le_max_left _ _)).trans_lt hl
  · intro k t
    apply (ENNReal.ofReal_lt_ofReal_iff he).mp
    exact ((le_iSup_of_le k (le_iSup (fun t:ASEPBrownianInterval=>ENNReal.ofReal |x.eval k t-y.eval k (l t)|) t)).trans (le_max_right _ _)).trans_lt hl
theorem asepJ1RightContinuousSeparation (x y:ASEPJ1Path)(hx:asepJ1RightContinuous x)(hy:asepJ1RightContinuous y)(h:dist x y=0):x=y:=by
  cases x with
  | mk X =>
    cases y with
    | mk Y =>
      congr 1
      funext k t
      change X k t=Y k t
      by_contra hne
      let e:=|X k t-Y k t|
      have he:0<e:=abs_pos.mpr (sub_ne_zero.mpr hne)
      by_cases ht:t.val=1
      · obtain ⟨l,hl,hp⟩:=asepJ1DistZeroTimeChange ⟨X⟩ ⟨Y⟩ h e he
        have htop:t=(⊤:ASEPBrownianInterval):=Subtype.ext ht
        have H:=hp k t
        rw [show l t=t by rw [htop,OrderIso.map_top]] at H
        exact (lt_irrefl e H)
      · have ht':t.val<1:=lt_of_le_of_ne t.property.2 ht
        obtain ⟨δ,hδ,hX⟩:= (Metric.continuousWithinAt_iff.mp (hx k t)) (e/4) (by positivity)
        obtain ⟨γ,hγ,hY⟩:= (Metric.continuousWithinAt_iff.mp (hy k t)) (e/4) (by positivity)
        let a:=min (min δ γ) (min (1-t.val) e)/4
        have ha:0<a:=by unfold a;exact div_pos (lt_min (lt_min hδ hγ) (lt_min (sub_pos.mpr ht') he)) (by norm_num)
        have haδ:a≤δ/4:=div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
        have haγ:a≤γ/4:=div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
        have hat:a≤(1-t.val)/4:=div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
        have hae:a≤e/4:=div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
        let s:ASEPBrownianInterval:=⟨t.val+a,⟨by linarith [t.property.1],by linarith⟩⟩
        obtain ⟨l,hl,hp⟩:=asepJ1DistZeroTimeChange ⟨X⟩ ⟨Y⟩ h a ha
        have hs:t≤s:=by change t.val≤t.val+a;linarith
        have hst:dist s t=a:=by rw [Subtype.dist_eq,Real.dist_eq];change |t.val+a-t.val|=a;rw [add_sub_cancel_left,abs_of_pos ha]
        have hlt:t≤l s:=by
          change t.val≤(l s:ℝ)
          have H:=hl s
          change |(l s:ℝ)-(t.val+a)|<a at H
          linarith [neg_abs_le ((l s:ℝ)-(t.val+a))]
        have hls:dist (l s) t<γ:=by
          have H:dist (l s) s<a:=by rw [Subtype.dist_eq,Real.dist_eq];exact hl s
          linarith [dist_triangle (l s) s t]
        have h1:=hX hs (by rw [hst];linarith)
        have h2:=hY hlt hls
        change dist (X k s) (X k t)<e/4 at h1
        change dist (Y k (l s)) (Y k t)<e/4 at h2
        have h3:=hp k s
        change |X k s-Y k (l s)|<a at h3
        rw [Real.dist_eq] at h1 h2
        have H:=abs_sub_le (X k t) (X k s) (Y k t)
        have H':=abs_sub_le (X k s) (Y k (l s)) (Y k t)
        rw [abs_sub_comm (X k t) (X k s)] at H
        change e≤|X k s-X k t|+|X k s-Y k t| at H
        linarith
abbrev ASEPJ1CadlagPath:={x:ASEPJ1Path//asepJ1Cadlag x}
instance :MetricSpace ASEPJ1CadlagPath where
  eq_of_dist_eq_zero {x y} h:=Subtype.ext (asepJ1RightContinuousSeparation x.val y.val x.property.1 y.property.1 h)
#print axioms asepJ1DistZeroTimeChange
#print axioms asepJ1RightContinuousSeparation
#print axioms instMetricSpaceASEPJ1CadlagPath
end
end ASEPTwoPin
