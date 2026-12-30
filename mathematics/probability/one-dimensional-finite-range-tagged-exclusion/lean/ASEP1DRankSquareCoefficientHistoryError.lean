import ASEP1DRankSquareCoefficientIntegral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankSquareCoefficient_history_change_bound (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s d:NNReal) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s):
    |(∫a in B,actualRankSquareCoefficientAt S p a (s+d) ∂pathLaw S ρ hρ hρ1 p hp)-
      ∫a in B,actualRankSquareCoefficientAt S p a s ∂pathLaw S ρ hρ hρ1 p hp|
      ≤(d:ℝ)*rankSquareCoefficientRateConstant S p+rankSquareCoefficientTaylorConstant S p*(d:ℝ)^2:=by
  by_cases hd:d=0
  · subst d;simp
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let g:=fun u:ASEPFiniteRangeMarkedState D=>rankSquareCoefficient S p (lineConfig u.1)
  have hg:Measurable g:=(rankSquareCoefficient_measurable S p).comp (lineConfig_measurable.comp measurable_fst)
  have C:0≤(d:ℝ)*rankSquareCoefficientRateConstant S p+rankSquareCoefficientTaylorConstant S p*(d:ℝ)^2:=
    add_nonneg (mul_nonneg d.2 (rankSquareCoefficientRateConstant_nonneg S p hp)) (mul_nonneg (rankSquareCoefficientTaylorConstant_nonneg S p hp) (sq_nonneg _))
  exact asepFiniteRangeMarkedHistoryPairUniformError D ρ hρ hρ1 q (embeddedRate_nonneg p hp)
    (by unfold D q;rw [embeddedSupport_total];exact hpos) s d (pos_iff_ne_zero.mpr hd) B hB (fun z=>g z.2) g
    (hg.comp measurable_snd) hg (rankSquareCoefficientBound S p) _ (rankSquareCoefficientBound_nonneg S p hp) C
    (fun z=>rankSquareCoefficient_bound S p hp _) (fun z=>rankSquareCoefficient_bound S p hp _)
    (fun u=>rankSquareCoefficient_transition_change_bound S p hp u (d:ℝ) d.2 hsmall)
theorem rankSquareCoefficient_history_integral_error (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s d:NNReal) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s):
    |(∫a in B,actualRankSquareCoefficientIntegral S p a s (s+d) ∂pathLaw S ρ hρ hρ1 p hp)-
      (∫a in B,(d:ℝ)*actualRankSquareCoefficientAt S p a s ∂pathLaw S ρ hρ hρ1 p hp)|
      ≤(d:ℝ)^2*(rankSquareCoefficientRateConstant S p+rankSquareCoefficientTaylorConstant S p*(d:ℝ)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let ν:=volume.restrict (Ioc (0:ℝ) (d:ℝ))
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  let f:=fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>fun v:ℝ=>actualRankSquareCoefficientAt S p a (s+v.toNNReal)
  have hf:Measurable (Function.uncurry f):=actualRankSquareCoefficientTimeShift_jointMeasurable S p hp s
  have hF:Integrable (Function.uncurry f) ((μ.restrict B).prod ν):=Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable (rankSquareCoefficientBound S p)
    (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs];exact rankSquareCoefficient_bound S p hp _)
  simp_rw [actualRankSquareCoefficientIntegral_rel]
  simp_rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(d:ℝ) from d.2)]
  change |(∫a in B,(∫v,f a v ∂ν) ∂μ)-∫a in B,(d:ℝ)*actualRankSquareCoefficientAt S p a s ∂μ|≤_
  rw [integral_integral_swap hF,integral_const_mul]
  have hA:Integrable (fun v=>∫a in B,f a v ∂μ) ν:=hF.integral_prod_right
  let g:=∫a in B,actualRankSquareCoefficientAt S p a s ∂μ
  have hG:(∫v,g ∂ν)=(d:ℝ)*g:=by
    rw [integral_const,smul_eq_mul]
    change (volume.restrict (Ioc (0:ℝ) (d:ℝ))).real Set.univ*g=_
    rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (show (0:ℝ)≤(d:ℝ) from d.2)]
  change |(∫v,∫a in B,f a v ∂μ ∂ν)-(d:ℝ)*g|≤_
  rw [←hG,←integral_sub hA (integrable_const g),←Real.norm_eq_abs]
  have H:=norm_integral_le_of_norm_le_const (μ:=ν) (f:=fun v=>(∫a in B,f a v ∂μ)-g)
    (C:=(d:ℝ)*rankSquareCoefficientRateConstant S p+rankSquareCoefficientTaylorConstant S p*(d:ℝ)^2)
    (by
      have hν:∀ᵐv∂ν,v∈Ioc (0:ℝ) (d:ℝ):=ae_restrict_mem measurableSet_Ioc
      filter_upwards [hν] with v hv
      have hv':v.toNNReal≤d:=by rw [←Real.toNNReal_coe (r:=d)];exact Real.toNNReal_mono hv.2
      have hv0:(v.toNNReal:ℝ)=v:=Real.coe_toNNReal _ hv.1.le
      have hsmall':(8*(∑z∈S,p z))*(v.toNNReal:ℝ)≤1/2:=(mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hv') (by positivity)).trans hsmall
      have H:=rankSquareCoefficient_history_change_bound S ρ hρ hρ1 p hp hpos s v.toNNReal hsmall' B hB
      rw [Real.norm_eq_abs]
      apply H.trans
      rw [hv0]
      exact add_le_add (mul_le_mul_of_nonneg_right hv.2 (rankSquareCoefficientRateConstant_nonneg S p hp))
        (mul_le_mul_of_nonneg_left (sq_le_sq' ((neg_nonpos.mpr (show (0:ℝ)≤(d:ℝ) from d.2)).trans hv.1.le) hv.2) (rankSquareCoefficientTaylorConstant_nonneg S p hp)))
  have hν:ν.real Set.univ=(d:ℝ):=by unfold ν Measure.real;rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (show (0:ℝ)≤(d:ℝ) from d.2)]
  rw [hν] at H
  apply H.trans_eq
  ring
#print axioms rankSquareCoefficient_history_change_bound
#print axioms rankSquareCoefficient_history_integral_error
end
end ASEP1D
