import RobinStripScalarEquation
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 2400000
theorem strip_limit_impossible (s:StripLimitData):False := by
  obtain ⟨P⟩:=strip_profiles_exist s
  let q:=s.odeCoefficient
  have hq:ContinuousOn q s.J:=(s.qcont.sub continuousOn_const).add continuousOn_const
  have hqm:Measurable q:=(s.qmeas.sub measurable_const).add measurable_const
  have hAL (i:Fin 2):IntervalLocalIntegral s.J (s.A i):=by
    intro a b hab
    exact (s.hALp i).locallyIntegrable (by norm_num) |>.integrableOn_isCompact isCompact_Icc
  have hBL (i:Fin 2):IntervalLocalIntegral s.J (P.B i):=by
    intro a b hab
    exact (P.hBL i).locallyIntegrable (by norm_num) |>.integrableOn_isCompact isCompact_Icc
  have hQL (i:Fin 2):IntervalLocalIntegral s.J (fun x=>q x*s.A i x):=by
    intro a b hab
    obtain ⟨C,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn (hq.mono hab)
    exact ((hAL i a b hab).bdd_mul' hqm.aestronglyMeasurable (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx;exact hC x hx))
  have hOff (i:Fin 2) (x:ℝ) (hx:x∉s.J):s.A i x=0:=by simp [StripLimitData.A,stripProfile,hx]
  have hGlobal (c:ℝ) (h:s.A 1=ᵐ[volume.restrict s.J] fun x=>c*s.A 0 x):s.A 1=ᵐ[volume] fun x=>c*s.A 0 x:=by
    have H:=ae_restrict_iff' s.Jopen.measurableSet |>.1 h
    filter_upwards [H] with x hx
    by_cases hX:x∈s.J
    · exact hx hX
    · simp [hOff _ _ hX]
  have hInner (i j:Fin 2):⟪s.V i,s.V j⟫_ℝ=stripCosMass s.k*(∫ x,s.A i x*s.A j x):=by
    rw [L2.inner_def]
    convert strip_profile_cross s.J s.a s.b s.k (s.V i) (s.V j) (s.hRank i) (s.hRank j) using 1
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by simp [mul_comm]
  have h00:stripCosMass s.k*(∫ x,s.A 0 x*s.A 0 x)=1:=by rw [←hInner 0 0,real_inner_self_eq_norm_sq,s.hO.norm_eq_one];norm_num
  have h11:stripCosMass s.k*(∫ x,s.A 1 x*s.A 1 x)=1:=by rw [←hInner 1 1,real_inner_self_eq_norm_sq,s.hO.norm_eq_one];norm_num
  have h01:stripCosMass s.k*(∫ x,s.A 0 x*s.A 1 x)=0:=by rw [←hInner];exact s.hO.inner_eq_zero (by decide)
  have hn:¬(s.A 0=ᵐ[volume.restrict s.J] 0):=by
    intro h
    have H:=ae_restrict_iff' s.Jopen.measurableSet |>.1 h
    have hG:s.A 0=ᵐ[volume] 0:=by
      filter_upwards [H] with x hx
      by_cases hX:x∈s.J
      · exact hx hX
      · exact hOff _ _ hX
    have hI:(∫ x,s.A 0 x*s.A 0 x)=0:=by
      rw [←integral_zero ℝ ℝ]
      apply integral_congr_ae
      filter_upwards [hG] with x hx
      simp [hx]
    rw [hI,mul_zero] at h00
    norm_num at h00
  obtain ⟨c,hc⟩:=weak_pair_ode_proportion s.J s.Jopen s.Jconv (s.A 0) (P.B 0) (s.A 1) (P.B 1) q
    (s.hAmeas 0) (P.hBm 0) (s.hAmeas 1) (P.hBm 1) hqm hq (hAL 0) (hBL 0) (hAL 1) (hBL 1) (hQL 0) (hQL 1)
    (P.hWeak 0) (strip_scalar_equation s P 0) (P.hWeak 1) (strip_scalar_equation s P 1) P.hW hn
  have hG:=hGlobal c hc
  have hI:(∫ x,s.A 0 x*s.A 1 x)=c*(∫ x,s.A 0 x*s.A 0 x):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    rw [hx];ring
  rw [hI,←mul_assoc,mul_comm (stripCosMass s.k) c,mul_assoc,h00,mul_one] at h01
  have hI':(∫ x,s.A 1 x*s.A 1 x)=0:=by
    rw [←integral_zero ℝ ℝ]
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    rw [hx,h01,zero_mul,mul_zero]
  rw [hI',mul_zero] at h11
  norm_num at h11
#print axioms strip_limit_impossible
end RobinFull
