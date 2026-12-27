import ChasmanRadialPrimitive

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1000000

lemma plate_radial_preprimitive_deriv (d:ℕ){h:ℝ→ℝ}(hc:Continuous h)(r:ℝ):
    HasDerivAt (plateRadialPrimitive d h) (plateRadialWeight d r*h r) r:=by
  exact actual_primitive_derivative ((continuous_id.pow (d-1)).mul hc) r

lemma plate_radial_primitive_below {d:ℕ}{h:ℝ→ℝ}{a r:ℝ}(ha:0<a)
    (hBelow:∀t,t≤a→h t=0)(hr:r≤a):plateRadialPrimitive d h r=0:=by
  unfold plateRadialPrimitive
  calc
    _=∫t in (0:ℝ)..r, (0:ℝ):=intervalIntegral.integral_congr (fun t ht=>by
      have H:t≤max 0 r:=ht.2
      rw [hBelow t (H.trans (max_le ha.le hr)),mul_zero])
    _=0:=by simp

lemma plate_radial_primitive_above {d:ℕ}{h:ℝ→ℝ}(hc:Continuous h){b r:ℝ}(hb:b<1)
    (hAbove:∀t,b≤t→h t=0)(hMean:(∫t in Ioc (0:ℝ) 1,plateRadialWeight d t*h t)=0)
    (hr:b≤r):plateRadialPrimitive d h r=0:=by
  have hw:Continuous (fun t=>plateRadialWeight d t*h t):=(continuous_id.pow (d-1)).mul hc
  have hI:(∫t in (1:ℝ)..r,plateRadialWeight d t*h t)=0:=by
    calc
      _=∫t in (1:ℝ)..r,(0:ℝ):=intervalIntegral.integral_congr (fun t ht=>by
        have H:min 1 r≤t:=ht.1
        rw [hAbove t ((le_min hb.le hr).trans H),mul_zero])
      _=0:=by simp
  unfold plateRadialPrimitive
  rw [←intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable 0 1) (hw.intervalIntegrable 1 r),
    intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1),hMean,hI,add_zero]

def plateRadialFluxCoefficient (d:ℕ)(h:ℝ→ℝ)(r:ℝ):ℝ:=
  plateRadialPrimitive d h r/r^d

lemma plate_radial_flux_below {d:ℕ}{h:ℝ→ℝ}{a r:ℝ}(ha:0<a)
    (hBelow:∀t,t≤a→h t=0)(hr:r≤a):plateRadialFluxCoefficient d h r=0:=by
  unfold plateRadialFluxCoefficient
  rw [plate_radial_primitive_below ha hBelow hr,zero_div]

lemma plate_radial_flux_above {d:ℕ}{h:ℝ→ℝ}(hc:Continuous h){b r:ℝ}(hb:b<1)
    (hAbove:∀t,b≤t→h t=0)(hMean:(∫t in Ioc (0:ℝ) 1,plateRadialWeight d t*h t)=0)
    (hr:b≤r):plateRadialFluxCoefficient d h r=0:=by
  unfold plateRadialFluxCoefficient
  rw [plate_radial_primitive_above hc hb hAbove hMean hr,zero_div]

lemma plate_radial_flux_deriv {d:ℕ}(hd:0<d){h:ℝ→ℝ}(hc:Continuous h){r:ℝ}(hr:0<r):
    HasDerivAt (plateRadialFluxCoefficient d h)
      ((h r-(d:ℝ)*plateRadialFluxCoefficient d h r)/r) r:=by
  have H:HasDerivAt (fun t:ℝ=>t^d) ((d:ℝ)*r^(d-1)) r:=by simpa using (hasDerivAt_id r).pow d
  have Q:HasDerivAt (plateRadialFluxCoefficient d h)
    ((plateRadialWeight d r*h r*r^d-plateRadialPrimitive d h r*((d:ℝ)*r^(d-1)))/(r^d)^2) r:=
    (plate_radial_preprimitive_deriv d hc r).div H (pow_ne_zero _ hr.ne')
  convert Q using 1
  unfold plateRadialFluxCoefficient plateRadialWeight
  have he:r^d=r^(d-1)*r:=by rw [←pow_succ,show d-1+1=d by omega]
  rw [he]
  field_simp [hr.ne',pow_ne_zero _ hr.ne'] <;> ring

lemma plate_radial_flux_contDiff {d:ℕ}(hd:0<d){h:ℝ→ℝ}(hc:Continuous h){a:ℝ}(ha:0<a)
    (hBelow:∀t,t≤a→h t=0):ContDiff ℝ 1 (plateRadialFluxCoefficient d h):=by
  have hP:ContDiff ℝ 1 (plateRadialPrimitive d h):=by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun r=>(plate_radial_preprimitive_deriv d hc r).differentiableAt,?_⟩
    have E:deriv (plateRadialPrimitive d h)=(fun r=>plateRadialWeight d r*h r):=funext (fun r=>(plate_radial_preprimitive_deriv d hc r).deriv)
    rw [E];exact (continuous_id.pow (d-1)).mul hc
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr:0<r
  · exact hP.contDiffAt.div ((contDiff_id.pow d).contDiffAt) (pow_ne_zero _ hr.ne')
  · have he:(fun _:ℝ=>(0:ℝ))=ᶠ[𝓝 r] plateRadialFluxCoefficient d h:=by
      filter_upwards [eventually_lt_nhds (show r<a by linarith)] with t ht
      exact (plate_radial_flux_below ha hBelow ht.le).symm
    exact contDiffAt_const.congr_of_eventuallyEq he.symm

theorem plate_radial_flux_mass_bound {d:ℕ}(hd:0<d){h:ℝ→ℝ}(hc:Continuous h)
    {a:ℝ}(ha:0<a)(hBelow:∀t,t≤a→h t=0)
    (hMean:(∫t in Ioc (0:ℝ) 1,plateRadialWeight d t*h t)=0):
    (∫r in Ioc (0:ℝ) 1,plateRadialWeight d r*(r*plateRadialFluxCoefficient d h r)^2)≤
      (∫t in Ioc (0:ℝ) 1,plateRadialWeight d t*(h t)^2)/(2*((d:ℝ)+2)):=by
  let μ:=volume.restrict (Ioc (0:ℝ) 1)
  let E:=∫t in Ioc (0:ℝ) 1,plateRadialWeight d t*(h t)^2
  let A:=plateRadialFluxCoefficient d h
  have hC:Continuous A:=(plate_radial_flux_contDiff hd hc ha hBelow).continuous
  have hw:Continuous (plateRadialWeight d):=continuous_id.pow _
  have h1:Integrable (fun r=>plateRadialWeight d r*(r*A r)^2) μ:=
    ((hw.mul ((continuous_id.mul hC).pow 2)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h2:Integrable (fun r=>E*((r-r^(d+1))/(d:ℝ))) μ:=
    (((continuous_const.mul ((continuous_id.sub (continuous_id.pow (d+1))).div_const _))).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hPoint:∀ᵐr∂μ,plateRadialWeight d r*(r*A r)^2≤E*((r-r^(d+1))/(d:ℝ)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hP:=plate_radial_primitive_bound hd h hc hMean hr.1.le hr.2
    have hwpos:0<plateRadialWeight d r:=pow_pos hr.1 _
    have H:plateRadialWeight d r*(r*A r)^2=(plateRadialPrimitive d h r)^2/plateRadialWeight d r:=by
      unfold A plateRadialFluxCoefficient plateRadialWeight
      rw [show r^d=r^(d-1)*r by rw [←pow_succ,show d-1+1=d by omega]]
      field_simp [hr.1.ne',pow_ne_zero _ hr.1.ne'] <;> ring
    rw [H]
    apply (div_le_iff₀ hwpos).mpr
    have HE:E*((r-r^(d+1))/(d:ℝ))*plateRadialWeight d r=E*(r^d*(1-r^d)/(d:ℝ)):=by
      unfold plateRadialWeight
      rw [pow_succ,show r^d=r^(d-1)*r by rw [←pow_succ,show d-1+1=d by omega]]
      ring
    rw [HE];exact hP
  have HH:=integral_mono_ae h1 h2 hPoint
  rw [integral_const_mul,integral_div,integral_sub] at HH
  · change _≤E*(((∫r in Ioc (0:ℝ) 1,r)-(∫r in Ioc (0:ℝ) 1,r^(d+1)))/(d:ℝ)) at HH
    have hJ(n:ℕ)(hn:0<n):(∫r in Ioc (0:ℝ) 1,r^n)=1/((n:ℝ)+1):=by
      rw [←intervalIntegral.integral_of_le zero_le_one,integral_pow,one_pow,zero_pow (by omega:n+1≠0),sub_zero]
    have hJ1:(∫r in Ioc (0:ℝ) 1,r)=1/((1:ℝ)+1):=by simpa using hJ 1 (by omega)
    rw [hJ1,hJ (d+1) (by omega)] at HH
    have hdR:0<(d:ℝ):=by exact_mod_cast hd
    have HC:E*(((1:ℝ)/(1+1)-1/((d:ℝ)+1+1))/(d:ℝ))=E/(2*((d:ℝ)+2)):=by
      field_simp [hdR.ne',show (d:ℝ)+1+1≠0 by positivity,show (d:ℝ)+2≠0 by positivity]
      <;> ring
    push_cast at HH
    rw [HC] at HH
    exact HH
  · exact continuous_id.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  · exact (continuous_id.pow (d+1)).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self

#print axioms plate_radial_flux_contDiff
#print axioms plate_radial_flux_mass_bound
end
end ChasmanFreePlate
