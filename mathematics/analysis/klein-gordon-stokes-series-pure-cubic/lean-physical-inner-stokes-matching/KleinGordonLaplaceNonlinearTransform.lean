import KleinGordonWeightedLaplaceConvolution

open scoped ENNReal NNReal Convolution
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1600000

noncomputable def innerNonlinear (d : ℕ→ℂ) (v : Wiener) : Wiener :=
  ∑' n,d n • wienerPowerPositive v (n+3)

theorem exponentialRayWeight_source (d : ℕ→ℂ) (s : ℂ) (f : ℝ→Wiener)
    (hs : ∀ t : ℝ,Summable (fun n=>d n • rayFold f (n+3) t)) :
    exponentialRayWeight s (rayNonlinear d f)=rayNonlinear d (exponentialRayWeight s f) := by
  funext t
  unfold exponentialRayWeight rayNonlinear
  have h := (ContinuousLinearMap.lsmul ℂ ℂ (Complex.exp (-s*(t:ℂ))) : Wiener→L[ℂ] Wiener).map_tsum (hs t)
  change Complex.exp (-s*(t:ℂ)) • (∑' n,d n • rayFold f (n+3) t)=
    (∑' n,Complex.exp (-s*(t:ℂ)) • (d n • rayFold f (n+3) t)) at h
  rw [h]
  apply tsum_congr
  intro n
  change Complex.exp (-s*(t:ℂ)) • (d n • rayFold f (n+3) t)=
    d n • rayFold (exponentialRayWeight s f) (n+3) t
  rw [←exponentialRayWeight_fold,exponentialRayWeight,smul_comm]

/-- Full nonlinear Laplace transformation, including the infinitely many
odd powers. Absolute L1 summability follows from the small weighted ray
norm, so this is a justified integral/sum interchange. -/
theorem full_nonlinear_laplace_transform (d : ℕ→ℂ) (A : ℝ) (hA : 0<A)
    (hd : ∀ n,‖d n‖≤A^(n+1)) (s : ℂ) (f : ℝ→Wiener)
    (hf : BoundedIntegrable (exponentialRayWeight s f))
    (hs : ∀ t : ℝ,Summable (fun n=>d n • rayFold f (n+3) t))
    (hsmall : A*(∫ t,‖exponentialRayWeight s f t‖)<1) :
    (∫ t,exponentialRayWeight s (rayNonlinear d f) t)=
      innerNonlinear d (∫ t,exponentialRayWeight s f t) := by
  let g := exponentialRayWeight s f
  let X := ∫ t,‖g t‖
  have hX : 0≤X := integral_nonneg (fun _=>norm_nonneg _)
  let Q : ℕ→ℝ→Wiener := fun n t=>d n • rayFold g (n+3) t
  have hi (n : ℕ) : Integrable (Q n) := by
    change Integrable (d n • rayFold g (n+3))
    exact (rayFold_boundedIntegrable g hf _).1.smul _
  have hN : Summable (fun n=>∫ t,‖Q n t‖) := by
    have hGeom := (summable_geometric_of_lt_one (mul_nonneg hA.le hX) hsmall).mul_left (A*X^3)
    apply hGeom.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _))
    intro n
    change (∫ t,‖Q n t‖)≤A*X^3*(A*X)^n
    have hF := rayFold_integral_norm_le g hf (n+3)
    unfold Q
    simp_rw [norm_smul]
    rw [integral_const_mul]
    calc
      _ ≤ A^(n+1)*X^(n+3) := mul_le_mul (hd n) hF (integral_nonneg (fun _=>norm_nonneg _)) (by positivity)
      _ = _ := by rw [pow_succ A,pow_add X,mul_pow];ring
  rw [exponentialRayWeight_source d s f hs]
  change (∫ t,∑' n,Q n t)=_
  rw [←integral_tsum_of_summable_integral_norm hi hN]
  unfold innerNonlinear
  apply tsum_congr
  intro n
  change (∫ t,d n • rayFold g (n+3) t)=_
  rw [integral_smul,integral_rayFold_power g hf]

end KGActual
#print axioms KGActual.full_nonlinear_laplace_transform
