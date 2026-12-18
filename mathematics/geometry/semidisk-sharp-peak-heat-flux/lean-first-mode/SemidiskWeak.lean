import SemidiskVariationalLower

noncomputable section
namespace SemidiskModel
open Set Filter Function MeasureTheory
open scoped ContDiff Topology

/-- Weak Dirichlet eigen-equation on all compact interior tests, for the actual model. -/
theorem weak_mode {k j : ℝ} (hk : 0<k) {f : Point → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ domain (j/k)) :
    (∫ p in domain (j/k), dx f p*modeX k p.1 p.2 + dy f p*modeY k p.1 p.2) =
      ∫ p in domain (j/k), k^2*(f p)*(mode k p) := by
  let Ω := domain (j/k)
  let X (p : Point) := f p * modeX k p.1 p.2
  let Y (p : Point) := f p * modeY k p.1 p.2
  have CX : ContDiff ℝ 1 X := supported_mul_contDiff (isOpen_domain _) (modeX_smoothOn k _) hf hs
  have CY : ContDiff ℝ 1 Y := supported_mul_contDiff (isOpen_domain _) (modeY_smoothOn k _) hf hs
  have cX : HasCompactSupport X := hc.mul_right
  have cY : HasCompactSupport Y := hc.mul_right
  have XI : Integrable (dx X) := (dx_cont CX).integrable_of_hasCompactSupport (cX.fderiv_apply ℝ (1,0))
  have YI : Integrable (dy Y) := (dy_cont CY).integrable_of_hasCompactSupport (cY.fderiv_apply ℝ (0,1))
  have hX₀ (p : Point) (hp : p ∉ Ω) : dx X p = 0 := by
    have W : p ∉ tsupport X := fun h => hp (hs (tsupport_mul_subset_left h))
    unfold dx
    rw [fderiv_of_notMem_tsupport ℝ W,ContinuousLinearMap.zero_apply]
  have hY₀ (p : Point) (hp : p ∉ Ω) : dy Y p = 0 := by
    have W : p ∉ tsupport Y := fun h => hp (hs (tsupport_mul_subset_left h))
    unfold dy
    rw [fderiv_of_notMem_tsupport ℝ W,ContinuousLinearMap.zero_apply]
  have DX := integral_dx_compact CX cX
  have DY := integral_dy_compact CY cY
  have DI₀ : (∫ p in Ω, dx X p + dy Y p) = 0 := by
    have E : ∫ p in Ω, dx X p + dy Y p = ∫ p : Point, dx X p + dy Y p := by
      rw [← integral_indicator (domain_measurable _)]
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : p∈Ω
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp,hX₀ p hp,hY₀ p hp,zero_add]
    rw [E,integral_add XI YI,DX,DY,zero_add]
  have EqOnΩ : EqOn (fun p => dx X p + dy Y p)
      (fun p => (dx f p*modeX k p.1 p.2 + dy f p*modeY k p.1 p.2) - k^2*(f p)*(mode k p)) Ω := by
    rintro ⟨x,y⟩ hp
    have hR := radius_pos_of_y_pos hp.1
    have E₁ := ((dx_hasDerivAt (hf.differentiable le_rfl (x,y))).mul (modeX_hasDerivX k hR))
    have E₂ := ((dy_hasDerivAt (hf.differentiable le_rfl (x,y))).mul (modeY_hasDerivY k hR))
    have hx := (dx_hasDerivAt (CX.differentiable le_rfl (x,y))).unique E₁
    have hy := (dy_hasDerivAt (CY.differentiable le_rfl (x,y))).unique E₂
    dsimp only
    rw [hx,hy]
    have PDE := model_pointwise_helmholtz k hR
    linear_combination (f (x,y))*PDE
  have HI : IntegrableOn (fun p => k^2*(f p)*(mode k p)) Ω := by
    have CS : ContDiff ℝ 1 (fun p => f p * mode k p) :=
      supported_mul_contDiff (isOpen_domain _) ((mode_smoothOn k _).of_le (by norm_num)) hf hs
    have CI : Integrable (fun p => f p*mode k p) :=
      CS.continuous.integrable_of_hasCompactSupport hc.mul_right
    have := CI.const_mul (k^2)
    apply Integrable.integrableOn
    simpa only [mul_assoc] using this
  have A : IntegrableOn (fun p => dx X p + dy Y p) Ω := (XI.add YI).integrableOn
  have B := A.congr_fun EqOnΩ (domain_measurable _)
  have EI : IntegrableOn (fun p => dx f p*modeX k p.1 p.2 + dy f p*modeY k p.1 p.2) Ω := by
    have C : IntegrableOn _ Ω := B.add HI
    apply C.congr_fun _ (domain_measurable _)
    intro p hp
    simp only [Pi.add_apply]
    ring
  rw [setIntegral_congr_fun (domain_measurable _) EqOnΩ,integral_sub EI HI] at DI₀
  exact sub_eq_zero.mp DI₀

#print axioms weak_mode
