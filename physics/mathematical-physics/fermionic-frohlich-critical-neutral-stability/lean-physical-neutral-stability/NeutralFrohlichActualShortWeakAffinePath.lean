import NeutralFrohlichActualShortWeakTranslation

/-! Differentiate an actual affine pullback of the test along a smooth
radius path. Domination uses the compact support of the singular L¹
profile, not an assumed strong spatial L² derivative. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace NeutralFrohlichGram

theorem actual_L1_test_affine_path_derivative (f:PhysSpace→ℝ) (hf:Integrable f volume)
    (hsupp:∀ z,1≤‖z‖→f z=0)
    (φ:PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ)
    (a v:PhysSpace) (r dr:ℝ→ℝ) (ε D:ℝ) (hε:0<ε) (hD:0≤D)
    (hr:∀ t∈ball (0:ℝ) ε, HasDerivAt r (dr t) t)
    (hb:∀ t∈ball (0:ℝ) ε,|dr t|≤D) :
    HasDerivAt (fun t:ℝ=>∫ z,f z*φ (a+t•v+r t•z))
      (∫ z,f z*fderiv ℝ φ (a+r 0•z) (v+dr 0•z)) 0 := by
  obtain ⟨C,hC,hφb,hDb⟩:=actual_compact_test_global_bounds φ hφ hc
  let F := fun (t:ℝ) (z:PhysSpace)=>f z*φ (a+t•v+r t•z)
  let F' := fun (t:ℝ) (z:PhysSpace)=>f z*fderiv ℝ φ (a+t•v+r t•z) (v+dr t•z)
  have hF : ∀ t,AEStronglyMeasurable (F t) volume := by
    intro t
    exact hf.aestronglyMeasurable.mul (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hDA : ∀ t,AEStronglyMeasurable (F' t) volume := by
    intro t
    exact hf.aestronglyMeasurable.mul
      (((contDiff_one_iff_fderiv.mp hφ).2.comp (by fun_prop)).clm_apply (by fun_prop)).aestronglyMeasurable
  have h0:Integrable (F 0) volume := by
    apply (hf.norm.const_mul C).mono' (hF 0)
    apply Eventually.of_forall
    intro z
    rw [show F 0 z=f z*φ (a+(0:ℝ)•v+r 0•z) from rfl,norm_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hφb _) (norm_nonneg _)
  have hB : ∀ᵐ z ∂(volume:Measure PhysSpace),∀ t∈ball (0:ℝ) ε,
      ‖F' t z‖≤(C*(‖v‖+D))*‖f z‖ := by
    apply Eventually.of_forall
    intro z t ht
    by_cases hz:1≤‖z‖
    · simp [F',hsupp z hz]
    have hz':‖z‖≤1:=le_of_lt (lt_of_not_ge hz)
    have hnorm:‖v+dr t•z‖≤‖v‖+D:=by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs]
      have hh:=mul_le_mul (hb t ht) hz' (norm_nonneg _) hD
      simpa only [mul_one] using add_le_add_left hh ‖v‖
    have hh:=((fderiv ℝ φ (a+t•v+r t•z)).le_opNorm (v+dr t•z)).trans
      (mul_le_mul (hDb _) hnorm (norm_nonneg _) hC)
    rw [show F' t z=f z*fderiv ℝ φ (a+t•v+r t•z) (v+dr t•z) from rfl,norm_mul,mul_comm (C*(‖v‖+D))]
    exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
  have hDiff : ∀ᵐ z ∂(volume:Measure PhysSpace),∀ t∈ball (0:ℝ) ε,
      HasDerivAt (fun s=>F s z) (F' t z) t := by
    apply Eventually.of_forall
    intro z t ht
    have hg : HasDerivAt (fun s:ℝ=>a+s•v+r s•z) (v+dr t•z) t := by
      simpa only [one_smul] using (((hasDerivAt_id t).smul_const v).const_add a).add ((hr t ht).smul_const z)
    exact (((hφ.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t hg).const_mul (f z))
  obtain ⟨_,h⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le hε
    (Eventually.of_forall hF) h0 (hDA 0) hB (hf.norm.const_mul (C*(‖v‖+D))) hDiff
  simpa [F,F'] using h

theorem actual_short_affine_physical_pairing (l:Fin 3) (φ:PhysSpace→ℝ)
    (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ) (a v:PhysSpace)
    (r dr:ℝ→ℝ) (ε D:ℝ) (hε:0<ε) (hD:0≤D)
    (hr:∀ t∈ball (0:ℝ) ε, HasDerivAt r (dr t) t)
    (hb:∀ t∈ball (0:ℝ) ε,|dr t|≤D) (hR:0<r 0) :
    HasDerivAt
      (fun t:ℝ=>∫ y,scaledShortProfile (r t) (r t)⁻¹ (fixedRadialH l) (a+t•v) y*φ y)
      (2*r 0*dr 0*(∫ z,fixedRadialH l z*φ (a+r 0•z))+
       (r 0)^2*(∫ z,fixedRadialH l z*fderiv ℝ φ (a+r 0•z) (v+dr 0•z))) 0 := by
  have hh:=actual_L1_test_affine_path_derivative (fixedRadialH l) (actual_fixed_H_integrable l)
    (unit_radial_H_exterior_zero actualUnitCutoff actual_unit_cutoff_properties.2.2.1 l)
    φ hφ hc a v r dr ε D hε hD hr hb
  have hr0:=hr 0 (mem_ball_self hε)
  have hmul:HasDerivAt (fun t:ℝ=>(r t)^2*(∫ z,fixedRadialH l z*φ (a+t•v+r t•z)))
    (2*r 0*dr 0*(∫ z,fixedRadialH l z*φ (a+r 0•z))+
       (r 0)^2*(∫ z,fixedRadialH l z*fderiv ℝ φ (a+r 0•z) (v+dr 0•z))) 0 := by
    convert (hr0.pow 2).mul hh using 1
    simp only [zero_smul,add_zero,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,Pi.pow_apply]
  apply hmul.congr_of_eventuallyEq
  have hpos:∀ᶠ t in 𝓝 (0:ℝ),0<r t := hr0.continuousAt (lt_mem_nhds hR)
  filter_upwards [hpos] with t ht
  let P:=fun z=>fixedRadialH l z*φ (radialAffine (r t) (a+t•v) z)
  have he(y:PhysSpace):scaledShortProfile (r t) (r t)⁻¹ (fixedRadialH l) (a+t•v) y*φ y=
      (r t)⁻¹*P ((r t)⁻¹•(y-(a+t•v))) := by
    unfold P scaledShortProfile
    rw [radial_affine_inverse _ ht _ _]
    ring
  simp_rw [he,integral_const_mul,translated_physical_scale_integral _ ht]
  have hcoef:(r t)⁻¹*(r t)^3=(r t)^2:=by field_simp [ht.ne']
  rw [←mul_assoc,hcoef]
  rfl

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_L1_test_affine_path_derivative
#print axioms NeutralFrohlichGram.actual_short_affine_physical_pairing
