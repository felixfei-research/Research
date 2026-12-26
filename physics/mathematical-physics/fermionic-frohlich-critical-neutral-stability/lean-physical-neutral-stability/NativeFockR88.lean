import NativeFockR87

/-! Exact weak product derivative at moving physical profile. No strong
derivative of the Coulomb-singular short vector is assumed. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

theorem actual_joint_short_weak_product (l:Fin 3) (φ:U×PhysSpace→ℝ)
    (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ)
    (X w:U) (a v:PhysSpace) (r dr:ℝ→ℝ) (ε D:ℝ) (hε:0<ε) (hD:0≤D)
    (hr:∀ t∈ball (0:ℝ) ε, HasDerivAt r (dr t) t)
    (hb:∀ t∈ball (0:ℝ) ε,|dr t|≤D) (hR:0<r 0) :
    deriv (fun t:ℝ=>∫ y,scaledShortProfile (r t) (r t)⁻¹ (fixedRadialH l) (a+t•v) y*φ (X+t•w,y)) 0 =
    deriv (fun t:ℝ=>∫ y,scaledShortProfile (r t) (r t)⁻¹ (fixedRadialH l) (a+t•v) y*φ (X,y)) 0 +
      (∫ y,scaledShortProfile (r 0) (r 0)⁻¹ (fixedRadialH l) a y*fderiv ℝ φ (X,y) (w,0)) := by
  have h1 := (actual_joint_short_affine_pairing l φ hφ hc X w a v r dr ε D hε hD hr hb hR).deriv
  have h2 := (actual_joint_short_affine_pairing l φ hφ hc X 0 a v r dr ε D hε hD hr hb hR).deriv
  simp only [smul_zero,add_zero] at h2
  obtain ⟨C,hC,_,hDb⟩ := compact_test_bounds_generic φ hφ hc
  have hf:=actual_fixed_H_integrable l
  have hg:Continuous (fun z=>fderiv ℝ φ (X,a+r 0•z)):=(contDiff_one_iff_fderiv.mp hφ).2.comp (by fun_prop)
  have hi : Integrable (fun z=>fixedRadialH l z*fderiv ℝ φ (X,a+r 0•z) (w,0)) volume := by
    apply (hf.norm.const_mul (C*‖w‖)).mono'
      (hf.aestronglyMeasurable.mul (hg.clm_apply continuous_const).aestronglyMeasurable)
    apply Eventually.of_forall
    intro z
    rw [Pi.mul_apply,norm_mul,mul_comm (C*‖w‖)]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ φ (X,a+r 0•z)).le_opNorm (w,0)).trans
      (by simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg w)] using
        mul_le_mul_of_nonneg_right (hDb (X,a+r 0•z)) (norm_nonneg w))) (norm_nonneg _)
  have hj : Integrable (fun z=>fixedRadialH l z*fderiv ℝ φ (X,a+r 0•z) (0,v+dr 0•z)) volume := by
    apply (hf.norm.const_mul (C*(‖v‖+D))).mono'
      (hf.aestronglyMeasurable.mul (hg.clm_apply (by fun_prop)).aestronglyMeasurable)
    apply Eventually.of_forall
    intro z
    by_cases hz:1≤‖z‖
    · rw [Pi.mul_apply,show fixedRadialH l z=0 from unit_radial_H_exterior_zero _ actual_unit_cutoff_properties.2.2.1 l z hz,zero_mul,norm_zero,mul_zero]
    have hn:‖v+dr 0•z‖≤‖v‖+D:=by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs]
      have hh:=mul_le_mul (hb 0 (mem_ball_self hε)) (le_of_lt (lt_of_not_ge hz)) (norm_nonneg _) hD
      simpa only [mul_one] using add_le_add_left hh ‖v‖
    rw [Pi.mul_apply,norm_mul,mul_comm (C*(‖v‖+D))]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ φ (X,a+r 0•z)).le_opNorm (0,v+dr 0•z)).trans
      (mul_le_mul (hDb _) (by simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using hn)
        (norm_nonneg _) hC)) (norm_nonneg _)
  have he (z:PhysSpace) : fixedRadialH l z*fderiv ℝ φ (X,a+r 0•z) (w,v+dr 0•z)=
      fixedRadialH l z*fderiv ℝ φ (X,a+r 0•z) (w,0)+
        fixedRadialH l z*fderiv ℝ φ (X,a+r 0•z) (0,v+dr 0•z) := by
    rw [show (w,v+dr 0•z)=(w,0)+(0,v+dr 0•z) by simp,map_add,mul_add]
  rw [h1,h2,actual_short_scaled_pair_integral _ hR]
  simp_rw [he]
  rw [integral_add hi hj]
  ring

variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
def electronicDirection (i:ι) (v:PhysSpace) : ι→PhysSpace :=
  Function.update (fun _ => 0) i v

theorem actual_particle_move_line (X:ι→PhysSpace)(i:ι)(v:PhysSpace)(t:ℝ):
    particleCoordinateMove X i v t = X+t•electronicDirection i v := by
  funext j
  by_cases h:j=i
  · subst j
    simp [particleCoordinateMove,electronicDirection]
  · simp [particleCoordinateMove,electronicDirection,Function.update_of_ne h]

theorem actual_electronic_short_weak_product_ae
    (φ : (ι→PhysSpace)×PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ)
    (c0 α:ℝ)(hc0:0<c0)(hα:0<α):
    ∀ᵐ X:ι→PhysSpace ∂particleVolume ι,∀ i:ι,
      let R:=localRadius c0 α (nearestSeparation X i)
      let r(l:Fin 3):=actualRadiusPath X i i (physBasis l) c0 α
      let g(l:Fin 3):=actualParticleRadiusDerivative X c0 α i i l
      let F(l:Fin 3)(t:ℝ):=∫ y,scaledShortProfile (r l t) (r l t)⁻¹ (fixedRadialH l)
        (particleCoordinateMove X i (physBasis l) t i) y*φ (particleCoordinateMove X i (physBasis l) t,y)
      (∑ l:Fin 3,deriv (F l) 0)=
        -(∫ y,φ (X,y)*scaledShortProfile R ((R⁻¹)^2) fixedRadialShort (X i) y)+
        (∑ l:Fin 3,g l*(∫ y,scaledShortProfile R ((R⁻¹)^2) (fixedRadialD l) (X i) y*φ (X,y)))+
        (∑ l:Fin 3,∫ y,scaledShortProfile R R⁻¹ (fixedRadialH l) (X i) y*
          fderiv ℝ φ (X,y) (electronicDirection i (physBasis l),0)) := by
  filter_upwards [particleVolume_ae_regular_radii (ι:=ι) c0 α,
    actual_particle_short_commutator_weak_ae (ι:=ι) c0 α hc0 hα] with X hX hFixed i
  dsimp only
  let R:=localRadius c0 α (nearestSeparation X i)
  let test := fun y:PhysSpace=>φ (X,y)
  have htest : ContDiff ℝ 1 test := hφ.comp (by fun_prop)
  have hctest : HasCompactSupport test := joint_slice_compact φ hc X
  have hf := hFixed i test htest hctest
  dsimp only at hf
  -- Rewrite concrete moving coordinates and radii before summing.
  have he (l:Fin 3) :
      deriv (fun t:ℝ=>∫ y,scaledShortProfile (actualRadiusPath X i i (physBasis l) c0 α t)
        (actualRadiusPath X i i (physBasis l) c0 α t)⁻¹ (fixedRadialH l)
        (particleCoordinateMove X i (physBasis l) t i) y*φ (particleCoordinateMove X i (physBasis l) t,y)) 0 =
      deriv (fun t:ℝ=>∫ y,scaledShortProfile (actualRadiusPath X i i (physBasis l) c0 α t)
        (actualRadiusPath X i i (physBasis l) c0 α t)⁻¹ (fixedRadialH l)
        (particleCoordinateMove X i (physBasis l) t i) y*φ (X,y)) 0 +
      ∫ y,scaledShortProfile R R⁻¹ (fixedRadialH l) (X i) y*fderiv ℝ φ (X,y) (electronicDirection i (physBasis l),0) := by
    obtain ⟨ε,hε,h⟩:=actual_radius_path_differentiable_near_regular X hX.1 c0 α hX.2.1 hX.2.2 i i (physBasis l)
    have hR:=actual_short_frame_radius_pos X hX.1 c0 α hc0 hα i
    have hr0:=actual_radius_path_zero X i i (physBasis l) c0 α
    have H:=actual_joint_short_weak_product l φ hφ hc X (electronicDirection i (physBasis l)) (X i) (physBasis l)
      (actualRadiusPath X i i (physBasis l) c0 α) (deriv (actualRadiusPath X i i (physBasis l) c0 α))
      ε (‖physBasis l‖/4) hε (by positivity) (fun t ht=>(h t ht).1) (fun t ht=>(h t ht).2)
      (by simpa [hr0] using hR)
    simp_rw [show ∀ t : ℝ, particleCoordinateMove X i (physBasis l) t i = X i+t•physBasis l from
      fun t=>by simp [particleCoordinateMove], actual_particle_move_line]
    simpa only [actual_radius_path_zero] using H
  simp_rw [he,Finset.sum_add_distrib]
  rw [show (∑ l:Fin 3,deriv (fun t:ℝ=>∫ y,scaledShortProfile (actualRadiusPath X i i (physBasis l) c0 α t)
        (actualRadiusPath X i i (physBasis l) c0 α t)⁻¹ (fixedRadialH l)
        (particleCoordinateMove X i (physBasis l) t i) y*φ (X,y)) 0) =
        -(∫ y,φ (X,y)*scaledShortProfile R ((R⁻¹)^2) fixedRadialShort (X i) y)+
        ∑ l:Fin 3,actualParticleRadiusDerivative X c0 α i i l*(∫ y,scaledShortProfile R ((R⁻¹)^2) (fixedRadialD l) (X i) y*φ (X,y)) from hf]

end NeutralFrohlichFock
