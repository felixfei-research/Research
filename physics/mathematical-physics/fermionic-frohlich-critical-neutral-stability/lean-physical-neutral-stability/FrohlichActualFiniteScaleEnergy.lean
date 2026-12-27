import FrohlichActualFirstDifferenceEnergy

noncomputable section
set_option maxHeartbeats 450000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace Interval
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E:Type*}[Fintype κ][DecidableEq κ]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

/-- The bounded-frequency-loss analogue in real space is controlled over
all positive scales by the exact double-difference telescoping law. -/
theorem actual_second_difference_scale_finite (u:(κ→PhysSpace)→E)(hu:ContDiff ℝ 1 u)(hc:HasCompactSupport u)
    (A:κ→PhysSpace)(a b:ℝ)(ha:0<a)(hab:2*a≤b):
    ∫ t in a..b,(t⁻¹)^3*actualSecondDiffMass u A t≤
      4*Real.log 2*actualDirectionEnergy u A:=by
  let D:=actualDirectionEnergy u A
  let f:=fun t:ℝ=>(t⁻¹)^3*actualFirstDiffMass u A t
  let g:=fun t:ℝ=>(t⁻¹)^3*actualSecondDiffMass u A t
  have hD:0≤D:=actual_direction_energy_nonneg u A
  have hfab:∀ t:ℝ,0<t→0≤f t∧f t≤D*t⁻¹ :=by
    intro t ht
    constructor
    · exact mul_nonneg (pow_nonneg (inv_nonneg.mpr ht.le) _) (first_diff_mass_nonneg u A t)
    · have H:=mul_le_mul_of_nonneg_left (actual_first_diff_energy_bound u hu hc A t)
        (pow_nonneg (inv_nonneg.mpr ht.le) 3)
      have he:(t⁻¹)^3*(t^2*D)=D*t⁻¹:=by field_simp [ht.ne'] <;> ring
      exact H.trans_eq he
  have hfm:Measurable f:=(measurable_id.inv.pow_const 3).mul
    (actual_first_diff_mass_measurable u hu.continuous hc A)
  have hgm:Measurable g:=(measurable_id.inv.pow_const 3).mul
    (actual_second_diff_mass_measurable u hu.continuous hc A)
  have hgb(t:ℝ)(ht:0<t):0≤g t∧g t≤4*(D*t⁻¹):=by
    constructor
    · exact mul_nonneg (pow_nonneg (inv_nonneg.mpr ht.le) _) (second_diff_mass_nonneg u A t)
    · have H:=actual_second_diff_mass_telescoping u hu.continuous hc A t
      have H1:=mul_le_mul_of_nonneg_left
        (show actualSecondDiffMass u A t≤4*actualFirstDiffMass u A t by
          linarith [first_diff_mass_nonneg u A (2*t)])
        (pow_nonneg (inv_nonneg.mpr ht.le) 3)
      unfold g
      calc
        _≤(t⁻¹)^3*(4*actualFirstDiffMass u A t):=H1
        _=4*f t:=by unfold f;ring
        _≤_:=mul_le_mul_of_nonneg_left (hfab t ht).2 (by norm_num)
  have Hf(s t:ℝ)(hs:0<s)(hst:s≤t):IntervalIntegrable f volume s t:=by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
    have hcont:ContinuousOn (fun x:ℝ=>D*x⁻¹) (Icc s t):=
      continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx=>ne_of_gt (hs.trans_le hx.1)))
    have hI:= hcont.integrableOn_compact (μ:=volume) isCompact_Icc
    apply (hI.mono_set (show Ioc s t⊆Icc s t from Ioc_subset_Icc_self)).mono' hfm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hfab x (hs.trans hx.1)).1]
    exact (hfab x (hs.trans hx.1)).2
  have Hg(s t:ℝ)(hs:0<s)(hst:s≤t):IntervalIntegrable g volume s t:=by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
    have hcont:ContinuousOn (fun x:ℝ=>4*(D*x⁻¹)) (Icc s t):=
      continuousOn_const.mul (continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx=>ne_of_gt (hs.trans_le hx.1))))
    have hI:= hcont.integrableOn_compact (μ:=volume) isCompact_Icc
    apply (hI.mono_set (show Ioc s t⊆Icc s t from Ioc_subset_Icc_self)).mono' hgm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hgb x (hs.trans hx.1)).1]
    exact (hgb x (hs.trans hx.1)).2
  have hb:0<b:=by linarith
  have h2a:0<2*a:=by positivity
  have hab':a≤b:=by linarith
  have haa:a≤2*a:=by linarith
  have hbb:b≤2*b:=by linarith
  have hii:IntervalIntegrable (fun t=>f (2*t)) volume a b:=by
    have H:= (Hf (2*a) (2*b) h2a (by linarith)).comp_mul_left (c:=2)
    rwa [show 2*a/2=a by ring,show 2*b/2=b by ring] at H
  have he(t:ℝ):g t=4*f t-8*f (2*t):=by
    unfold f g
    rw [actual_second_diff_mass_telescoping u hu.continuous hc A t]
    by_cases ht:t=0
    · simp [ht]
    · have hi:((2*t)⁻¹)^3=(t⁻¹)^3/8:=by field_simp [ht] <;> ring
      rw [hi]
      ring
  have hId: (∫ t in a..b,g t)=4*((∫ t in a..b,f t)-(∫ t in 2*a..2*b,f t)):=by
    simp_rw [he]
    rw [intervalIntegral.integral_sub ((Hf _ _ ha hab').const_mul 4) (hii.const_mul 8),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left f (by norm_num:(2:ℝ)≠0)]
    simp only [smul_eq_mul]
    ring
  have hA:=intervalIntegral.integral_add_adjacent_intervals (Hf _ _ ha haa) (Hf _ _ h2a hab)
  have hB:=intervalIntegral.integral_add_adjacent_intervals (Hf _ _ h2a hab) (Hf _ _ hb hbb)
  have hC:0≤∫ t in b..2*b,f t:=intervalIntegral.integral_nonneg hbb (fun t ht=>(hfab t (hb.trans_le ht.1)).1)
  have hdom:IntervalIntegrable (fun t:ℝ=>D*t⁻¹) volume a (2*a):=
    ContinuousOn.intervalIntegrable_of_Icc haa
      (continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht=>ne_of_gt (ha.trans_le ht.1))))
  have hAup:=intervalIntegral.integral_mono_on haa (Hf _ _ ha haa) hdom
    (fun t ht=>(hfab t (ha.trans_le ht.1)).2)
  have hnot:0∉[[a,2*a]]:=by
    rw [uIcc_of_le haa]
    intro H
    exact ha.not_ge H.1
  have Hlog:(∫ t in a..2*a,D*t⁻¹)=D*Real.log 2:=by
    have he:2*a/a=(2:ℝ):=by field_simp [ha.ne']
    rw [intervalIntegral.integral_const_mul,integral_inv hnot,he]
  rw [Hlog] at hAup
  change (∫ t in a..b,g t)≤_
  rw [hId]
  linarith


end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_second_difference_scale_finite
