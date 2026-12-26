import LondonActualSignedGreenPhysical
import LondonActualSmearReservedMain

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Any radial charge gives an actual radial Coulomb convolution, by
orthogonal change of variables in the given Haar measure. -/
theorem actual_london_radial_potential (ζ:E→ℝ)
    (hRad:∀x y:E, ‖x‖=‖y‖→ζ x=ζ y)(x y:E)(hxy:‖x‖=‖y‖):
    londonChargePotential μ ζ x=londonChargePotential μ ζ y:=by
  let e:E≃ₗᵢ[ℝ] E:=(Submodule.span ℝ {x-y})ᗮ.reflection
  have he:e x=y:=Submodule.reflection_sub hxy
  have hmap:μ.map e=μ:=by
    have H:=MeasureTheory.Measure.isAddLeftInvariant_eq_smul μ (volume:Measure E)
    conv_lhs => rw [H,Measure.map_smul,e.measurePreserving.map_eq]
    exact H.symm
  have hp:MeasurePreserving e μ μ:=⟨e.continuous.measurable,hmap⟩
  have hi:=hp.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z:E=>ζ z*londonCoulombKernel y z)
  unfold londonChargePotential
  rw [←hi]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z=>by
    change ζ z*londonCoulombKernel x z=ζ (e z)*londonCoulombKernel y (e z)
    rw [hRad (e z) z (e.norm_map z),←he]
    unfold londonCoulombKernel
    rw [←e.map_sub,e.norm_map])

/-- Radial test profiles may be constant near zero. The norm
singularity then disappears, giving an actual C¹ test on all E. -/
theorem actual_london_radial_test
    (φ g:ℝ→ℝ)(hφ:Continuous φ)(hg:Continuous g)(hD:∀t,HasDerivAt φ (g t) t)
    {a:ℝ}(ha:0<a)(hConst:∀t≤a,φ t=φ 0)(hZero:∀t≤a,g t=0):
    let U:=fun x:E=>φ ‖x‖
    let V:=fun x:E=>(g ‖x‖/‖x‖) • x
    Continuous U ∧ Continuous V ∧ ∀x,HasFDerivAt U (innerSL ℝ (V x)) x:=by
  dsimp only
  refine ⟨hφ.comp continuous_norm,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro x
    by_cases hx:x=0
    · subst x
      apply (continuousAt_const (y:=(0:E))).congr
      filter_upwards [(continuous_norm.continuousAt (x:=(0:E))).eventually (gt_mem_nhds (show ‖(0:E)‖<a by simpa using ha))] with y hy
      simp [hZero ‖y‖ hy.le,hZero 0 ha.le]
    · exact (((hg.comp continuous_norm).continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx)).smul continuousAt_id)
  · intro x
    by_cases hx:x=0
    · subst x
      have H:(fun y:E=>φ ‖y‖)=ᶠ[𝓝 (0:E)] fun _=>φ 0:=by
        filter_upwards [(continuous_norm.continuousAt (x:=(0:E))).eventually (gt_mem_nhds (show ‖(0:E)‖<a by simpa using ha))] with y hy
        exact hConst ‖y‖ hy.le
      have HC:HasFDerivAt (fun _ : E=>φ 0) (0 : E →L[ℝ] ℝ) 0:=hasFDerivAt_const _ _
      simpa using HC.congr_of_eventuallyEq H
    · have H:=((hasFDerivAt_id (𝕜:=ℝ) x).norm_sq).sqrt (by simp [hx])
      have Hnorm:HasFDerivAt (fun y:E=>‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x:=by
        convert H using 1
        · ext y; simp
        · ext y
          simp [ContinuousLinearMap.smul_apply,Real.sqrt_sq (norm_nonneg x)]
          field_simp [norm_ne_zero_iff.mpr hx]
      convert (hD ‖x‖).comp_hasFDerivAt x Hnorm using 1
      ext y
      simp [ContinuousLinearMap.smul_apply,real_inner_smul_left,div_eq_mul_inv]
      ring

/-- Radial flux as an exact one-dimensional weak identity. This
uses the actual field weak Newton identity in the physical volume,
not a supplied ODE for its radial derivative. -/
theorem actual_london_radial_weak_flux
    (hDim:Module.finrank ℝ E=3)(ρ:E→ℝ)(P:E→ℝ)(F:E→E)(c:ℝ)
    (hRadρ:∀x y:E,‖x‖=‖y‖→ρ x=ρ y)
    (hRadP:∀x y:E,‖x‖=‖y‖→P x=P y)
    (hDP:∀x,HasFDerivAt P (innerSL ℝ (F x)) x)
    (hWeak:LondonWeakNewton μ ρ F c)
    (e:E)(he:‖e‖=1)
    (φ g:ℝ→ℝ)(hφ:Continuous φ)(hg:Continuous g)(hD:∀t,HasDerivAt φ (g t) t)
    {a b:ℝ}(ha:0<a)(hb:0<b)
    (hConst:∀t≤a,φ t=φ 0)(hZero:∀t≤a,g t=0)(hSupp:∀t≥b,φ t=0):
    (∫r in Ioi (0:ℝ),r^2*(inner ℝ (F (r • e)) e)*g r)=
      c*(∫r in Ioi (0:ℝ),r^2*ρ (r • e)*φ r):=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  let U:=fun x:E=>φ ‖x‖
  let V:=fun x:E=>(g ‖x‖/‖x‖) • x
  obtain ⟨hU,hV,hUV⟩:=actual_london_radial_test (E:=E) φ g hφ hg hD ha hConst hZero
  have H:=hWeak U V hU hV hUV ⟨b,hb,fun x hx=>hSupp ‖x‖ hx⟩
  have hLeft(x:E):inner ℝ (F x) (V x)=inner ℝ (F (‖x‖ • e)) e*g ‖x‖:=by
    by_cases hx:x=0
    · simp [V,hx,hZero 0 ha.le]
    · let v: E:=‖x‖⁻¹ • x
      have hv:‖v‖=1:=by
        simp [v,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hxv:‖x‖ • v=x:=by
        simp [v,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hp(v:E):HasDerivAt (fun t:ℝ=>P (t • v)) (inner ℝ (F (‖x‖ • v)) v) ‖x‖:=by
        convert (hDP _).comp_hasDerivAt _ ((hasDerivAt_id ‖x‖).smul_const v) using 1
        simp
      have hEq:(fun t:ℝ=>P (t • v))=(fun t:ℝ=>P (t • e)):=by
        funext t
        apply hRadP
        simp [norm_smul,hv,he]
      have hEqD:inner ℝ (F x) v=inner ℝ (F (‖x‖ • e)) e:=by
        have HV:=hp v
        rw [hEq] at HV
        have HH:=HV.unique (hp e)
        rwa [hxv] at HH
      rw [←hEqD]
      unfold V v
      simp [real_inner_smul_right,div_eq_mul_inv]
      ring
  have hRight(x:E):ρ x*U x=ρ (‖x‖ • e)*φ ‖x‖:=by
    rw [hRadρ x (‖x‖ • e) (by simp [norm_smul,he])]
  simp_rw [hLeft,hRight] at H
  change (∫x:E,(fun r:ℝ=>inner ℝ (F (r • e)) e*g r) ‖x‖ ∂μ)=c*(∫x:E,(fun r:ℝ=>ρ (r • e)*φ r) ‖x‖ ∂μ) at H
  rw [integral_fun_norm_addHaar μ (fun r:ℝ=>inner ℝ (F (r • e)) e*g r),integral_fun_norm_addHaar μ (fun r:ℝ=>ρ (r • e)*φ r),hDim] at H
  simp only [nsmul_eq_mul,smul_eq_mul,Nat.reduceSub,Nat.cast_ofNat] at H
  have hvol:0<μ.real (ball (0:E) 1):=
    ENNReal.toReal_pos ((isOpen_ball.measure_pos μ ⟨0,mem_ball_self zero_lt_one⟩).ne') measure_ball_lt_top.ne
  have hfactor:3*μ.real (ball (0:E) 1)≠0:=by positivity
  have hA:(∫r in Ioi (0:ℝ),r^2*(inner ℝ (F (r • e)) e*g r))=
      ∫r in Ioi (0:ℝ),r^2*(inner ℝ (F (r • e)) e)*g r:=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    ring
  have hB:(∫r in Ioi (0:ℝ),r^2*(ρ (r • e)*φ r))=
      ∫r in Ioi (0:ℝ),r^2*ρ (r • e)*φ r:=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    ring
  rw [hA,hB] at H
  exact mul_left_cancel₀ hfactor (by linarith only [H])
#print axioms actual_london_radial_potential
#print axioms actual_london_radial_test
#print axioms actual_london_radial_weak_flux
end
end LondonLower
