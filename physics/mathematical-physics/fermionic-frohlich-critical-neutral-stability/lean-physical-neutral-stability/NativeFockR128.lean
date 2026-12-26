import NativeFockR127

/-! Fixed-radius physical short fields, valid for any finite electron
index (including one). The compact moment derivative is integrated
by parts in the genuine position space, without nearest-radius
assumptions. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def fixedRadiusH (r:ℝ)(i:ι)(l:Fin 3)(X:ι→PhysSpace):PhysSpace→ℝ:=
  scaledShortProfile r r⁻¹ (fixedRadialH l) (X i)

def fixedRadiusS (r:ℝ)(i:ι)(X:ι→PhysSpace):PhysSpace→ℝ:=
  scaledShortProfile r ((r⁻¹)^2) fixedRadialShort (X i)

def fixedRadiusL (r:ℝ)(i:ι)(X:ι→PhysSpace):PhysSpace→ℝ:=
  scaledShortProfile r ((r⁻¹)^2) fixedRadialLong (X i)

theorem fixed_radius_coulomb_split (r:ℝ)(hr:0<r)(i:ι)(X:ι→PhysSpace)(y:PhysSpace):
    physicalCoulombField (X i) y=fixedRadiusL r i X y+fixedRadiusS r i X y := by
  rw [actual_physical_coulomb_field_scale r hr]
  unfold fixedRadiusL fixedRadiusS scaledShortProfile
  dsimp only
  rw [unit_radial_split actualUnitCutoff]
  unfold fixedRadialLong fixedRadialShort
  ring

def fixedShortMoment (φ:(ι→PhysSpace)×PhysSpace→ℝ)(r:ℝ)(i:ι)(l:Fin 3)(X:ι→PhysSpace):ℝ:=
  r^2*(∫ z,fixedRadialH l z*φ (X,X i+r•z))

theorem fixed_short_moment_compact (φ:(ι→PhysSpace)×PhysSpace→ℝ)(hc:HasCompactSupport φ)
    (r:ℝ)(i:ι)(l:Fin 3):HasCompactSupport (fixedShortMoment φ r i l) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
  intro X hX
  by_contra hh
  have hz(z:PhysSpace):φ (X,X i+r•z)=0:=by by_contra hn;exact hh ⟨_,subset_tsupport _ hn,rfl⟩
  exact hX (by simp [fixedShortMoment,hz])

theorem fixed_short_moment_lipschitz (φ:(ι→PhysSpace)×PhysSpace→ℝ)(hφ:ContDiff ℝ 1 φ)
    (hc:HasCompactSupport φ)(r:ℝ)(i:ι)(l:Fin 3):
    ∃ L:ℝ≥0,LipschitzWith L (fixedShortMoment φ r i l) := by
  obtain ⟨C,hC,hφb,hDb⟩:=compact_test_bounds_generic φ hφ hc
  let H:=∫ z,‖fixedRadialH l z‖
  have hH0:0≤H:=integral_nonneg (fun _=>norm_nonneg _)
  have hφLip(x y:(ι→PhysSpace)×PhysSpace):‖φ x-φ y‖≤C*‖x-y‖:=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _=>hφ.differentiable le_rfl x)
      (fun x _=>hDb x) convex_univ (mem_univ y) (mem_univ x)
  have hF(X:ι→PhysSpace):Integrable (fun z=>fixedRadialH l z*φ (X,X i+r•z)) volume:=by
    apply ((actual_fixed_H_integrable l).norm.const_mul C).mono'
      ((actual_fixed_H_integrable l).aestronglyMeasurable.mul (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable)
    apply Eventually.of_forall
    intro z
    rw [Pi.mul_apply,Function.comp_apply,norm_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hφb _) (norm_nonneg _)
  let A:=r^2*C*H
  have hA:0≤A:=by unfold A;positivity
  refine ⟨⟨A,hA⟩,LipschitzWith.of_dist_le_mul ?_⟩
  intro X Y
  rw [Real.dist_eq,←Real.norm_eq_abs,dist_eq_norm]
  unfold fixedShortMoment
  rw [←mul_sub,norm_mul,Real.norm_eq_abs (r^2),abs_of_nonneg (sq_nonneg r)]
  change _≤A*‖X-Y‖
  have hDiff:‖(∫ z,fixedRadialH l z*φ (X,X i+r•z))-(∫ z,fixedRadialH l z*φ (Y,Y i+r•z))‖≤C*H*‖X-Y‖:=by
    rw [←integral_sub (hF X) (hF Y)]
    rw [show C*H*‖X-Y‖=(C*‖X-Y‖)*H by ring,←integral_const_mul]
    apply norm_integral_le_of_norm_le ((actual_fixed_H_integrable l).norm.const_mul _)
    apply Eventually.of_forall;intro z
    have hdist:‖(X,X i+r•z)-(Y,Y i+r•z)‖≤‖X-Y‖:=by
      rw [Prod.norm_def,max_le_iff]
      constructor
      · rfl
      · change ‖X i+r•z-(Y i+r•z)‖≤_
        rw [add_sub_add_right_eq_sub]
        simpa [dist_eq_norm] using dist_le_pi_dist X Y i
    rw [←mul_sub,norm_mul,mul_comm (C*‖X-Y‖)]
    exact mul_le_mul_of_nonneg_left ((hφLip _ _).trans (mul_le_mul_of_nonneg_left hdist hC)) (norm_nonneg _)
  calc
    _≤r^2*(C*H*‖X-Y‖):=mul_le_mul_of_nonneg_left hDiff (sq_nonneg r)
    _=_:=by unfold A;ring

def fixedShortMomentDerivative (φ:(ι→PhysSpace)×PhysSpace→ℝ)(r:ℝ)(i:ι)(l:Fin 3)(X:ι→PhysSpace):ℝ:=
  r^2*(∫ z,fixedRadialH l z*fderiv ℝ φ (X,X i+r•z) (electronicDirection i (physBasis l),physBasis l))

theorem fixed_short_moment_derivative (φ:(ι→PhysSpace)×PhysSpace→ℝ)(hφ:ContDiff ℝ 1 φ)(hc:HasCompactSupport φ)
    (r:ℝ)(i:ι)(l:Fin 3)(X:ι→PhysSpace):
    HasDerivAt (fun t:ℝ=>fixedShortMoment φ r i l (X+t•electronicDirection i (physBasis l)))
      (fixedShortMomentDerivative φ r i l X) 0 := by
  have H:=actual_joint_L1_test_affine_derivative (fixedRadialH l) (actual_fixed_H_integrable l)
    (unit_radial_H_exterior_zero actualUnitCutoff actual_unit_cutoff_properties.2.2.1 l) φ hφ hc
    X (electronicDirection i (physBasis l)) (X i) (physBasis l) (fun _=>r) (fun _=>0) 1 0
    zero_lt_one le_rfl (fun t _=>hasDerivAt_const t r) (fun t _=>by norm_num)
  unfold fixedShortMoment fixedShortMomentDerivative
  convert H.const_mul (r^2) using 1
  · funext t
    simp [electronicDirection]
  · simp

theorem fixed_short_moment_derivative_integrated (φ:(ι→PhysSpace)×PhysSpace→ℝ)(hφ:ContDiff ℝ 1 φ)
    (hc:HasCompactSupport φ)(r:ℝ)(i:ι)(l:Fin 3):
    Integrable (fixedShortMomentDerivative φ r i l) (particleVolume ι)∧
      (∫ X,fixedShortMomentDerivative φ r i l X ∂particleVolume ι)=0 := by
  obtain ⟨L,hL⟩:=fixed_short_moment_lipschitz φ hφ hc r i l
  exact compact_lipschitz_directional_IBP _ _ _ _ L hL (fixed_short_moment_compact φ hc r i l)
    (Eventually.of_forall (fixed_short_moment_derivative φ hφ hc r i l))

end NeutralFrohlichFock
