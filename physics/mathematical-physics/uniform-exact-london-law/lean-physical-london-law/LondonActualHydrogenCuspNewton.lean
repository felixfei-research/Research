import LondonActualCuspRadialNewton
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_exterior_unit_profile_integrable (f:E→ℝ)(hf:Continuous f)
    (hs:∀z:E,1≤‖z‖→f z=0)(x:E)(hx:1<‖x‖):
    Integrable (fun z=>f z*londonCoulombKernel x z) μ:=by
  obtain ⟨_,B,hB,hBound⟩:=london_cont_unit_support_properties μ f hf hs
  let T:=closedBall (0:E) 1
  let D:=B*(‖x‖-1)⁻¹
  have hD:Integrable (T.indicator (fun _=>D)) μ:=
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne (by simp))
  apply hD.mono' (hf.measurable.mul (actual_london_coulomb_kernel_measurable x)).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  by_cases hz:z∈T
  · have hzn:‖z‖≤1:=by simpa [T,mem_closedBall,dist_zero_right] using hz
    have hTri:‖x‖≤‖x-z‖+‖z‖:=by simpa using norm_add_le (x-z) z
    have hLo:0<‖x‖-1:=by linarith
    have hSep:‖x‖-1≤‖x-z‖:=by linarith
    have hKle:londonCoulombKernel x z≤(‖x‖-1)⁻¹:=(inv_le_inv₀ (hLo.trans_le hSep) hLo).2 hSep
    rw [indicator_of_mem hz,norm_mul,Real.norm_of_nonneg (actual_london_coulomb_kernel_nonneg x z)]
    exact mul_le_mul (hBound z) hKle (actual_london_coulomb_kernel_nonneg x z) hB
  · have hh:1≤‖z‖:=le_of_lt (by simpa [T,mem_closedBall,dist_zero_right] using hz)
    simp [hs z hh,indicator_of_notMem hz]

/-- Exact Newton exterior averaging of compact radial measures at
arbitrary radius. The only regularity is the scalar C¹ profile;
the spatial density may have its actual Coulomb cusp. -/
theorem actual_london_cusp_radial_newton_scaled (hDim:Module.finrank ℝ E=3)
    (F F':ℝ→ℝ)(hF:Continuous F)(hF':Continuous F')(hD:∀t,HasDerivAt F (F' t) t)
    {b:ℝ}(hb:0<b)(hS:∀t≥b,F t=0)(hS':∀t≥b,F' t=0)
    (hPos:∀t≥(0:ℝ),0≤F t)
    (x:E)(hx:b<‖x‖):
    Integrable (fun z:E=>F ‖z‖*londonCoulombKernel x z) μ ∧
    londonUnitBlobPotential μ (fun z:E=>F ‖z‖) x=(∫z:E,F ‖z‖ ∂μ)*‖x‖⁻¹:=by
  let G:=fun t:ℝ=>F (b*t)
  let G':=fun t:ℝ=>F' (b*t)*b
  let ζ:=fun z:E=>G ‖z‖
  let u:=fun z:E=>F ‖z‖
  have hG:Continuous G:=by unfold G; fun_prop
  have hG':Continuous G':=by unfold G'; fun_prop
  have hGD:∀t,HasDerivAt G (G' t) t:=by
    intro t
    have hh:HasDerivAt (fun q:ℝ=>b*q) b t:=by simpa using ((hasDerivAt_id t).const_mul b)
    exact (hD (b*t)).comp t hh
  have hArg:∀t:ℝ,1≤t→b≤b*t:=by intro t ht; nlinarith [mul_nonneg hb.le (sub_nonneg.mpr ht)]
  have hGS:∀t≥(1:ℝ),G t=0:=fun t ht=>hS _ (hArg t ht)
  have hGS':∀t≥(1:ℝ),G' t=0:=by intro t ht; simp [G',hS' _ (hArg t ht)]
  have hGP:∀t≥(0:ℝ),0≤G t:=fun t ht=>hPos _ (mul_nonneg hb.le ht)
  have hx':1<‖b⁻¹ • x‖:=by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hb.le),←div_eq_inv_mul]
    exact (lt_div_iff₀ hb).2 (by linarith)
  have hN:=actual_london_cusp_radial_newton μ hDim G G' hG hG' hGD hGS hGS' hGP (b⁻¹ • x) hx'
  have hI:=london_exterior_unit_profile_integrable μ ζ (hG.comp continuous_norm) (fun z hz=>hGS _ hz) (b⁻¹ • x) hx'
  have hScale:=actual_london_smear_potential_scale μ hDim ζ x 0 hb (by simpa using hI)
  have hBlob:∀z:E,londonBlob ζ 0 b z=(b^3)⁻¹*u z:=by
    intro z
    unfold londonBlob ζ G u
    rw [sub_zero,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hb.le),←mul_assoc,mul_inv_cancel₀ hb.ne',one_mul]
  have hMass: (∫z:E,ζ z ∂μ)=(b^3)⁻¹*(∫z:E,u z ∂μ):=by
    rw [←actual_london_blob_mass μ hDim ζ 0 hb]
    simp_rw [hBlob]
    rw [integral_const_mul]
  have hInt:Integrable (fun z:E=>u z*londonCoulombKernel x z) μ:=by
    have HH:=hScale.1.const_mul (b^3)
    simp_rw [hBlob] at HH
    convert HH using 1
    funext z
    field_simp [hb.ne']
  have hPot:londonSmearPotential μ ζ 0 b x=(b^3)⁻¹*londonUnitBlobPotential μ u x:=by
    unfold londonSmearPotential londonUnitBlobPotential
    simp_rw [hBlob,mul_assoc]
    rw [integral_const_mul]
  rw [hPot,sub_zero,hN,hMass] at hScale
  refine ⟨hInt,?_⟩
  change londonUnitBlobPotential μ u x=(∫z:E,u z ∂μ)*‖x‖⁻¹
  have H:=hScale.2
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hb.le),mul_inv,inv_inv] at H
  apply (mul_left_cancel₀ (pow_ne_zero 3 hb.ne'))
  rw [show b^3*londonUnitBlobPotential μ u x=b^3*(b^3*londonSmearPotential μ ζ 0 b x) by
        rw [hPot]; field_simp [hb.ne']]
  rw [hPot]
  field_simp [hb.ne'] at H ⊢
  linarith

/-- The actual normalized hydrogen cutoff neutral charge has exactly
zero exterior electrostatic potential (no cusp smoothness input). -/
theorem actual_london_hydrogen_cutoff_neutral_exterior (hDim:Module.finrank ℝ E=3)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0)
    {s:ℝ}(hs:0<s)(x:E)(hx:s/10<‖x‖):
    let ρ:=fun z:E=>(londonGroundCutOrbital μ χ s z)^2
    Integrable (fun z:E=>ρ z*londonCoulombKernel x z) μ ∧
    londonUnitBlobPotential μ ρ x=‖x‖⁻¹:=by
  intro ρ
  let M:=Real.sqrt (londonHydrogenMass μ)
  let β:=Real.sqrt (londonGroundCutMass μ χ s)
  let k:=fun t:ℝ=>Real.exp (-t)/M*χ (t/s)/β
  let d:=fun t:ℝ=>(-Real.exp (-t)/M*χ (t/s)+Real.exp (-t)/M*(χ' (t/s)/s))/β
  let F:=fun t:ℝ=>k t^2
  let F':=fun t:ℝ=>2*k t*d t
  have hk:Continuous k:=by unfold k; fun_prop
  have hd:Continuous d:=by unfold d; fun_prop
  have hkd:∀t,HasDerivAt k (d t) t:=by
    intro t
    have hE:HasDerivAt (fun r:ℝ=>Real.exp (-r)) (-Real.exp (-t)) t:=by
      convert (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg) using 1 <;> simp
    convert ((hE.div_const M).mul ((hD (t/s)).comp t ((hasDerivAt_id t).div_const s))).div_const β using 1
    dsimp [k,d,Function.comp_def,Pi.mul_apply]
    ring
  have hFd:∀t,HasDerivAt F (F' t) t:=by
    intro t
    simpa [F,F',pow_one] using (hkd t).pow 2
  have hF:Continuous F:=hk.pow 2
  have hF':Continuous F':=by unfold F'; fun_prop
  have Harg:∀t≥s/10,(1/10:ℝ)≤t/s:=by intro t ht; apply (le_div_iff₀ hs).2; linarith
  have hFk:∀t≥s/10,k t=0:=by intro t ht; simp [k,hχout _ (Harg t ht)]
  have hFS:∀t≥s/10,F t=0:=by intro t ht; simp [F,hFk t ht]
  have hFS':∀t≥s/10,F' t=0:=by intro t ht; simp [F',hFk t ht]
  obtain ⟨hI,hEq⟩:=actual_london_cusp_radial_newton_scaled μ hDim F F' hF hF' hFd (show 0<s/10 by positivity) hFS hFS' (fun t _=>sq_nonneg _) x hx
  have hρ:(fun z:E=>F ‖z‖)=ρ:=by
    funext z
    rfl
  rw [hρ] at hEq
  have hm:(∫z:E,ρ z ∂μ)=1:=(actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout hs).2.1.2
  refine ⟨?_,by rw [hEq,hm,one_mul]⟩
  exact hI

#print axioms actual_london_cusp_radial_newton_scaled
#print axioms actual_london_hydrogen_cutoff_neutral_exterior
end
end LondonLower
