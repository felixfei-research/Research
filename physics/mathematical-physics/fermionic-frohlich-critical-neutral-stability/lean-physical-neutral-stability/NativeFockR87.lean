import NativeFockR86
import NeutralFrohlichActualMovingShortWeakPairing

/-! An electronic-dependent compact test through the exact moving
short-profile pairing. Differentiate an L¹ affine pullback, not the
singular short field strongly in L². -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

theorem compact_test_bounds_generic (φ:U→ℝ) (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ):
    ∃ C:ℝ,0≤C ∧ (∀ y,‖φ y‖≤C) ∧ (∀ y,‖fderiv ℝ φ y‖≤C) := by
  obtain ⟨C,hC⟩ : BddAbove ((fun x=>‖φ x‖) '' tsupport φ) :=
    hc.isCompact.bddAbove_image hφ.continuous.norm.continuousOn
  have hd := hc.fderiv ℝ
  obtain ⟨D,hD⟩ : BddAbove ((fun x=>‖fderiv ℝ φ x‖) '' tsupport (fderiv ℝ φ)) :=
    hd.isCompact.bddAbove_image (contDiff_one_iff_fderiv.mp hφ).2.norm.continuousOn
  refine ⟨max 0 (max C D),le_max_left _ _,?_,?_⟩
  · intro y
    by_cases hy:y∈tsupport φ
    · exact (hC ⟨y,hy,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hz:φ y=0:=by by_contra hn;exact hy (subset_closure hn)
      simp only [hz,norm_zero]
      exact le_max_left _ _
  · intro y
    by_cases hy:y∈tsupport (fderiv ℝ φ)
    · exact (hD ⟨y,hy,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have hz:fderiv ℝ φ y=0:=by by_contra hn;exact hy (subset_closure hn)
      simp only [hz,norm_zero]
      exact le_max_left _ _

theorem actual_joint_L1_test_affine_derivative (f:PhysSpace→ℝ) (hf:Integrable f volume)
    (hsupp:∀ z,1≤‖z‖→f z=0)
    (φ:U×PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ)
    (X w:U) (a v:PhysSpace) (r dr:ℝ→ℝ) (ε D:ℝ) (hε:0<ε) (hD:0≤D)
    (hr:∀ t∈ball (0:ℝ) ε, HasDerivAt r (dr t) t)
    (hb:∀ t∈ball (0:ℝ) ε,|dr t|≤D) :
    HasDerivAt (fun t:ℝ=>∫ z,f z*φ (X+t•w,a+t•v+r t•z))
      (∫ z,f z*fderiv ℝ φ (X,a+r 0•z) (w,v+dr 0•z)) 0 := by
  obtain ⟨C,hC,hφb,hDb⟩:=compact_test_bounds_generic φ hφ hc
  let F := fun (t:ℝ) (z:PhysSpace)=>f z*φ (X+t•w,a+t•v+r t•z)
  let F' := fun (t:ℝ) (z:PhysSpace)=>f z*fderiv ℝ φ (X+t•w,a+t•v+r t•z) (w,v+dr t•z)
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
    rw [show F 0 z=f z*φ (X+(0:ℝ)•w,a+(0:ℝ)•v+r 0•z) from rfl,norm_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hφb _) (norm_nonneg _)
  have hB : ∀ᵐ z ∂(volume:Measure PhysSpace),∀ t∈ball (0:ℝ) ε,
      ‖F' t z‖≤(C*(‖w‖+‖v‖+D))*‖f z‖ := by
    apply Eventually.of_forall
    intro z t ht
    by_cases hz:1≤‖z‖
    · simp [F',hsupp z hz]
    have hz':‖z‖≤1:=le_of_lt (lt_of_not_ge hz)
    have hvnorm:‖v+dr t•z‖≤‖v‖+D:=by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs]
      have hh:=mul_le_mul (hb t ht) hz' (norm_nonneg _) hD
      simpa only [mul_one] using add_le_add_left hh ‖v‖
    have hnorm:‖(w,v+dr t•z)‖≤‖w‖+‖v‖+D:=by
      rw [Prod.norm_def,max_le_iff]
      constructor <;> linarith [norm_nonneg w,norm_nonneg v]
    have hh:=((fderiv ℝ φ (X+t•w,a+t•v+r t•z)).le_opNorm (w,v+dr t•z)).trans
      (mul_le_mul (hDb _) hnorm (norm_nonneg _) hC)
    rw [show F' t z=f z*fderiv ℝ φ (X+t•w,a+t•v+r t•z) (w,v+dr t•z) from rfl,norm_mul,mul_comm (C*(‖w‖+‖v‖+D))]
    exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
  have hDiff : ∀ᵐ z ∂(volume:Measure PhysSpace),∀ t∈ball (0:ℝ) ε,
      HasDerivAt (fun s=>F s z) (F' t z) t := by
    apply Eventually.of_forall
    intro z t ht
    have hg1 : HasDerivAt (fun s:ℝ=>X+s•w) w t := by
      simpa only [one_smul] using ((hasDerivAt_id t).smul_const w).const_add X
    have hg2 : HasDerivAt (fun s:ℝ=>a+s•v+r s•z) (v+dr t•z) t := by
      simpa only [one_smul] using (((hasDerivAt_id t).smul_const v).const_add a).add ((hr t ht).smul_const z)
    have hg : HasDerivAt (fun s:ℝ=>(X+s•w,a+s•v+r s•z)) (w,v+dr t•z) t := hg1.prodMk hg2
    exact (((hφ.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t hg).const_mul (f z))
  obtain ⟨_,h⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le hε
    (Eventually.of_forall hF) h0 (hDA 0) hB (hf.norm.const_mul (C*(‖w‖+‖v‖+D))) hDiff
  simpa [F,F'] using h

theorem actual_joint_short_affine_pairing (l:Fin 3) (φ:U×PhysSpace→ℝ)
    (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ)
    (X w:U) (a v:PhysSpace) (r dr:ℝ→ℝ) (ε D:ℝ) (hε:0<ε) (hD:0≤D)
    (hr:∀ t∈ball (0:ℝ) ε, HasDerivAt r (dr t) t)
    (hb:∀ t∈ball (0:ℝ) ε,|dr t|≤D) (hR:0<r 0) :
    HasDerivAt
      (fun t:ℝ=>∫ y,scaledShortProfile (r t) (r t)⁻¹ (fixedRadialH l) (a+t•v) y*φ (X+t•w,y))
      (2*r 0*dr 0*(∫ z,fixedRadialH l z*φ (X,a+r 0•z))+
       (r 0)^2*(∫ z,fixedRadialH l z*fderiv ℝ φ (X,a+r 0•z) (w,v+dr 0•z))) 0 := by
  have hh:=actual_joint_L1_test_affine_derivative (fixedRadialH l) (actual_fixed_H_integrable l)
    (unit_radial_H_exterior_zero actualUnitCutoff actual_unit_cutoff_properties.2.2.1 l)
    φ hφ hc X w a v r dr ε D hε hD hr hb
  have hr0:=hr 0 (mem_ball_self hε)
  have hmul:HasDerivAt (fun t:ℝ=>(r t)^2*(∫ z,fixedRadialH l z*φ (X+t•w,a+t•v+r t•z)))
    (2*r 0*dr 0*(∫ z,fixedRadialH l z*φ (X,a+r 0•z))+
       (r 0)^2*(∫ z,fixedRadialH l z*fderiv ℝ φ (X,a+r 0•z) (w,v+dr 0•z))) 0 := by
    convert (hr0.pow 2).mul hh using 1
    simp only [zero_smul,add_zero,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,Pi.pow_apply]
  apply hmul.congr_of_eventuallyEq
  have hpos:∀ᶠ t in 𝓝 (0:ℝ),0<r t := hr0.continuousAt (lt_mem_nhds hR)
  filter_upwards [hpos] with t ht
  exact actual_short_scaled_pair_integral _ ht _ l (fun y=>φ (X+t•w,y))

end NeutralFrohlichFock
