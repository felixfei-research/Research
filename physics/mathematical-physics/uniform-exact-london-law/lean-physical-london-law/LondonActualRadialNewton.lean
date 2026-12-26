import LondonActualRadialNewtonODE

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Newton's exact shell inequality and exterior equality for the
physical Coulomb potential of a nonnegative normalized C¹ radial
density supported in the unit ball. No radial shell identity is
supplied: derive its flux from the actual point kernel divergence,
then use the potential decay at infinity to fix the integration constant. -/
theorem actual_london_radial_unit_newton
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(grad:E→E)
    (hζ:Continuous ζ)(hGrad:Continuous grad)
    (hDeriv:∀v,HasFDerivAt ζ (innerSL ℝ (grad v)) v)
    (hζI:Integrable ζ μ)(hGradI:Integrable grad μ)
    (hMass:(∫v,ζ v ∂μ)=1)(hPos:∀v,0≤ζ v)
    {B C:ℝ}(hB:0≤B)(hC:0≤C)(hBound:∀v,‖ζ v‖≤B)(hGBound:∀v,‖grad v‖≤C)
    (hSupp:∀v,1≤‖v‖→ζ v=0)(hGSupp:∀v,1≤‖v‖→grad v=0)
    (hRad:∀x y:E,‖x‖=‖y‖→ζ x=ζ y):
    (∀x:E,x≠0→londonUnitBlobPotential μ ζ x≤‖x‖⁻¹) ∧
      (∀x:E,1≤‖x‖→londonUnitBlobPotential μ ζ x=‖x‖⁻¹):=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  obtain ⟨e,he⟩:=exists_norm_eq E (show (0:ℝ)≤1 by norm_num)
  let c:=3*μ.real (ball (0:E) 1)
  have hc:0<c:=by
    unfold c
    exact mul_pos (by norm_num) (ENNReal.toReal_pos ((isOpen_ball.measure_pos μ ⟨0,mem_ball_self zero_lt_one⟩).ne') measure_ball_lt_top.ne)
  let P:=londonChargePotential μ ζ
  let F:=londonShiftedCoulomb μ grad
  let u:=fun t:ℝ=>P (t • e)
  let Z:=fun r:ℝ=>r^2*ζ (r • e)
  let W:=fun r:ℝ=>r^2*inner ℝ (F (r • e)) e
  let M:=fun r:ℝ=>∫s in 0..r,Z s
  obtain ⟨hPC,hFC,hPD⟩:=actual_london_charge_potential_continuity_gradient μ hDim ζ grad hζ hGrad hDeriv hC hBound hGBound hSupp hGSupp
  have hFirst:=actual_london_point_kernel_first_weak μ hDim ζ grad hζ hGrad hDeriv hζI hGradI hB hC hBound hGBound hSupp hGSupp
  have hWeak:LondonWeakNewton μ ζ F c:=actual_london_charge_weak_newton_from_point_kernel μ hDim ζ grad hζ hζI hB hBound c hFirst
    (actual_london_point_kernel_second_weak μ hDim)
  have hW:Continuous W:=by unfold W F;exact (continuous_id.pow 2).mul ((hFC.comp (continuous_id.smul continuous_const)).inner continuous_const)
  have hZ:Continuous Z:=by unfold Z;fun_prop
  have hWeakR:∀(φ g:ℝ→ℝ),Continuous φ→Continuous g→(∀t,HasDerivAt φ (g t) t)→
      ∀a b:ℝ,0<a→0<b→(∀t≤a,φ t=φ 0)→(∀t≤a,g t=0)→(∀t≥b,φ t=0)→
      (∫r in Ioi (0:ℝ),W r*g r)=c*(∫r in Ioi (0:ℝ),Z r*φ r):=by
    intro φ g hφ hg hD a b ha hb hConst hg0 hS
    exact actual_london_radial_weak_flux μ hDim ζ P F c hRad (actual_london_radial_potential μ ζ hRad) hPD hWeak e he φ g hφ hg hD ha hb hConst hg0 hS
  have hFlux(t:ℝ)(ht:0<t):W t= -c*M t:=actual_london_radial_flux_identity W Z hW hZ c hWeakR ht
  have hRadEq:ζ=(fun x:E=>ζ (‖x‖ • e)):=by
    funext x
    exact hRad x _ (by simp [norm_smul,he])
  have hZI:IntegrableOn Z (Ioi (0:ℝ)):=by
    have H:=hζI
    rw [hRadEq] at H
    rw [integrable_fun_norm_addHaar μ (f:=fun r:ℝ=>ζ (r • e)),hDim] at H
    simpa [Z,smul_eq_mul] using H
  have hMassR:c*(∫r in Ioi (0:ℝ),Z r)=1:=by
    have H:=hMass
    rw [hRadEq,integral_fun_norm_addHaar μ (fun r:ℝ=>ζ (r • e)),hDim] at H
    simp only [nsmul_eq_mul,smul_eq_mul,Nat.reduceSub,Nat.cast_ofNat] at H
    simpa [c,Z,mul_assoc] using H
  have hML(t:ℝ)(ht:0<t):c*M t≤1:=by
    have H:M t≤∫r in Ioi (0:ℝ),Z r:=by
      unfold M
      rw [intervalIntegral.integral_of_le ht.le]
      apply setIntegral_mono_set hZI (Eventually.of_forall (fun r=>mul_nonneg (sq_nonneg _) (hPos _)))
      exact Eventually.of_forall (fun r (hr:r∈Ioc 0 t)=>hr.1)
    exact (mul_le_mul_of_nonneg_left H hc.le).trans_eq hMassR
  have hME(t:ℝ)(ht:1≤t):c*M t=1:=by
    have hp:0<t:=zero_lt_one.trans_le ht
    have H:M t=∫r in Ioi (0:ℝ),Z r:=by
      unfold M
      rw [intervalIntegral.integral_of_le hp.le]
      have hSub:Ioc (0:ℝ) t⊆Ioi 0:=fun _ hx=>hx.1
      rw [←restrict_restrict_of_subset hSub]
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      intro hr'
      have hrt:t<r:=lt_of_not_ge (fun h=>hr' ⟨hr,h⟩)
      have hn:1≤‖r • e‖:=by
        simpa [norm_smul,he,abs_of_pos (show 0<r from hr)] using ht.trans hrt.le
      simp [Z,hSupp _ hn]
    rw [H,hMassR]
  have huD(t:ℝ):HasDerivAt u (inner ℝ (F (t • e)) e) t:=by
    convert (hPD (t • e)).comp_hasDerivAt t ((hasDerivAt_id t).smul_const e) using 1
    simp [F]
  have hu:Continuous u:=continuous_iff_continuousAt.mpr (fun t=>(huD t).continuousAt)
  let v:=fun r:ℝ=>u r-r⁻¹
  have hvD(t:ℝ)(ht:0<t):HasDerivAt v ((1-c*M t)/t^2) t:=by
    have H:inner ℝ (F (t • e)) e= -(c*M t)/t^2:=by
      have A:=hFlux t ht
      change t^2*inner ℝ (F (t • e)) e= -c*M t at A
      apply (eq_div_iff (pow_ne_zero _ ht.ne')).2
      linarith
    convert (huD t).sub (hasDerivAt_inv ht.ne') using 1
    rw [H]
    ring
  have hvC:ContinuousOn v (Ioi (0:ℝ)):=hu.continuousOn.sub (continuousOn_inv₀.mono (by intro x hx; exact ne_of_gt hx))
  have hMono:MonotoneOn v (Ioi (0:ℝ)):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _) hvC
    · intro t ht
      exact (hvD t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hh:0<t:=interior_subset ht
      rw [(hvD t hh).deriv]
      exact div_nonneg (sub_nonneg.mpr (hML t hh)) (sq_nonneg _)
  have hAnti:AntitoneOn v (Ici (1:ℝ)):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (hvC.mono (fun x hx=>show 0<x from zero_lt_one.trans_le hx))
    · intro t ht
      exact (hvD t (zero_lt_one.trans_le (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have hh:1≤t:=interior_subset ht
      rw [(hvD t (zero_lt_one.trans_le hh)).deriv,hME t hh]
      simp
  have hExt(t:ℝ)(ht:1≤t):v t=v 1:=
    le_antisymm (hAnti (Set.mem_Ici.mpr (le_refl (1:ℝ))) (Set.mem_Ici.mpr ht) ht) (hMono (show (1:ℝ)∈Ioi 0 from Set.mem_Ioi.mpr (by norm_num)) (show t∈Ioi 0 from zero_lt_one.trans_le ht) ht)
  have hPosU(t:ℝ):0≤u t:=integral_nonneg (fun x=>mul_nonneg (hPos x) (actual_london_coulomb_kernel_nonneg _ _))
  have hFar(t:ℝ)(ht:2≤t):u t≤2*t⁻¹:=by
    have hp:0<t:=by linarith
    have hI:= (actual_london_unit_blob_potential_bound μ hDim ζ hζ.measurable hζI hMass hPos hB
      (fun x=>by simpa [Real.norm_of_nonneg (hPos x)] using hBound x) (t • e)).1
    change (∫x,ζ x*londonCoulombKernel (t • e) x ∂μ)≤_
    have H:=integral_mono hI (hζI.mul_const (2*t⁻¹)) (show (fun x:E=>ζ x*londonCoulombKernel (t • e) x)≤fun x=>ζ x*(2*t⁻¹) from by
      intro x
      by_cases hx:1≤‖x‖
      · simp [hSupp x hx]
      · have HN:t/2≤‖t • e-x‖:=by
          have HN:=norm_sub_norm_le (t • e) x
          rw [norm_smul,he,mul_one,Real.norm_of_nonneg hp.le] at HN
          linarith
        apply mul_le_mul_of_nonneg_left _ (hPos x)
        unfold londonCoulombKernel
        have hh:‖t • e-x‖⁻¹≤(t/2)⁻¹:=
          (inv_le_inv₀ ((show 0<t/2 by positivity).trans_le HN) (show 0<t/2 by positivity)).mpr HN
        exact hh.trans_eq (by field_simp [hp.ne'])
      )
    rw [integral_mul_const,hMass,one_mul] at H
    exact H
  have hUL:Tendsto u atTop (𝓝 0):=tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_inv_atTop_zero.const_mul (2:ℝ))) (Eventually.of_forall hPosU)
    (by filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht;exact hFar t ht)
  have hVL:Tendsto v atTop (𝓝 0):=by simpa [v] using hUL.sub tendsto_inv_atTop_zero
  have hVC:Tendsto v atTop (𝓝 (v 1)):=tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    exact (hExt t ht).symm)
  have hV1:v 1=0:=tendsto_nhds_unique hVC hVL
  have hVext(t:ℝ)(ht:1≤t):u t=t⁻¹:=by
    have H:=hExt t ht
    linarith only [show v t=u t-t⁻¹ from rfl,H,hV1]
  have hVle(t:ℝ)(ht:0<t):u t≤t⁻¹:=by
    by_cases hh:1≤t
    · exact (hVext t hh).le
    · have H:=hMono (show t∈Ioi 0 from ht) (show (1:ℝ)∈Ioi 0 from Set.mem_Ioi.mpr (by norm_num)) (le_of_not_ge hh)
      linarith only [show v t=u t-t⁻¹ from rfl,H,hV1]
  have hP(x:E):londonUnitBlobPotential μ ζ x=u ‖x‖:=actual_london_radial_potential μ ζ hRad x (‖x‖ • e) (by simp [norm_smul,he])
  exact ⟨fun x hx=>hP x ▸ hVle ‖x‖ (norm_pos_iff.mpr hx),fun x hx=>hP x ▸ hVext ‖x‖ hx⟩

#print axioms actual_london_radial_unit_newton
end
end LondonLower
