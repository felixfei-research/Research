import LiebActualChamberSignWeak

/-! Concrete C-infinity compactly supported scalar test functions on
the physical Euclidean coordinate space. Multiplication by the actual
regularized chamber sign is a test again, and its true derivative
realizes the tested product rule. Thus the weak gluing theorem no
longer assumes a separate test closure axiom. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace LiebFiniteSpinSewing
noncomputable section
set_option maxHeartbeats 1200000

structure ActualScalarSmoothTest (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  value : E→ℝ
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) value
  compact : HasCompactSupport value

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_regularized_wall_sign_smooth (ε : ℝ) (hε : 0<ε) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (regularizedWallSign ε) := by
  unfold regularizedWallSign
  exact contDiff_id.div (((contDiff_id.pow 2).add contDiff_const).sqrt (fun x=>by positivity))
    (fun x=> (Real.sqrt_pos.mpr (by positivity : 0<x^2+ε^2)).ne')

theorem actual_test_L2_of_compact
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (f : E→ℝ) (hC : Continuous f) (hK : HasCompactSupport f) : MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq hC.measurable.aestronglyMeasurable).mpr
  exact (hC.pow 2).integrable_of_hasCompactSupport (hK.comp_left (g:=fun x:ℝ=>x^2) (by simp))

theorem actual_smooth_test_value_L2
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (φ : ActualScalarSmoothTest E) : MemLp φ.value 2 μ :=
  actual_test_L2_of_compact μ φ.value φ.smooth.continuous φ.compact

theorem actual_smooth_test_direction_L2
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (φ : ActualScalarSmoothTest E) (e : E) : MemLp (fun x=>fderiv ℝ φ.value x e) 2 μ :=
  actual_test_L2_of_compact μ _ ((φ.smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const))
    (φ.compact.fderiv_apply ℝ e)

def actualWallSignSmoothTest (ε : ℝ) (hε : 0<ε) (L : E→L[ℝ]ℝ) (φ : ActualScalarSmoothTest E) :
    ActualScalarSmoothTest E where
  value x := regularizedWallSign ε (L x)*φ.value x
  smooth := ((actual_regularized_wall_sign_smooth ε hε).comp L.contDiff).mul φ.smooth
  compact := φ.compact.mul_left (f:=fun x=>regularizedWallSign ε (L x))

theorem actual_wall_sign_smooth_test_jet
    (ε : ℝ) (hε : 0<ε) (L : E→L[ℝ]ℝ) (φ : ActualScalarSmoothTest E) (x e : E) :
    fderiv ℝ (actualWallSignSmoothTest ε hε L φ).value x e=
      regularizedWallSign ε (L x)*fderiv ℝ φ.value x e+
        (L e*regularizedWallSignJet ε (L x))*φ.value x := by
  have hB := (actual_regularized_wall_sign_derivative ε (L x) hε).hasFDerivAt.comp x L.hasFDerivAt
  have hφ := (φ.smooth.differentiable (by simp) x).hasFDerivAt
  have hProd := hB.mul hφ
  change fderiv ℝ ((regularizedWallSign ε ∘ ⇑L)*φ.value) x e=_
  rw [hProd.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,smul_eq_mul,Function.comp_apply]
  ring

theorem actual_smooth_test_wall_sign_gluing
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {d : ℕ} (e : Fin d→E) (L : E→L[ℝ]ℝ)
    (V : E→ℝ) (W : Fin d→E→ℝ) (hV : Measurable V) (hW : ∀ j,Measurable (W j))
    (hVI : Integrable (fun x=>(V x)^2) μ) (hWI : ∀ j,Integrable (fun x=>(W j x)^2) μ)
    (hRatio : Integrable (fun x=>(V x/L x)^2) μ)
    (hZero : ∀ᵐ x ∂μ,L x=0→V x=0)
    (hWZero : ∀ j,∀ᵐ x ∂μ,L x=0→W j x=0)
    (hWeak : ActualScalarWeakPair μ (fun (φ : ActualScalarSmoothTest E)=>φ.value)
      (fun j φ x=>fderiv ℝ φ.value x (e j)) V W)
    (ε : ℕ→ℝ) (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0)) :
    let v (x : E) := literalWallSign (L x)*V x
    let w (j : Fin d) (x : E) := literalWallSign (L x)*W j x
    MemLp v 2 μ ∧ (∀ j,MemLp (w j) 2 μ) ∧
    ActualScalarWeakPair μ (fun (φ : ActualScalarSmoothTest E)=>φ.value)
      (fun j φ x=>fderiv ℝ φ.value x (e j)) v w ∧
    (∫ x,(v x)^2 ∂μ)=∫ x,(V x)^2 ∂μ ∧
    (∀ j,(∫ x,(w j x)^2 ∂μ)=∫ x,(W j x)^2 ∂μ) := by
  apply actual_wall_sign_weak_gluing μ (fun (φ : ActualScalarSmoothTest E)=>φ.value)
    (fun j φ x=>fderiv ℝ φ.value x (e j)) (actual_smooth_test_value_L2 μ)
    (fun j φ=>actual_smooth_test_direction_L2 μ φ (e j))
    L V W (fun j=>L (e j)) L.continuous.measurable hV hW hVI hWI hRatio hZero hWZero hWeak ε hε hεL
  intro n j φ
  exact ⟨actualWallSignSmoothTest (ε n) (hε n) L φ,fun _=>rfl,
    fun x=>actual_wall_sign_smooth_test_jet (ε n) (hε n) L φ x (e j)⟩

#print axioms actual_regularized_wall_sign_smooth
#print axioms actual_test_L2_of_compact
#print axioms actual_smooth_test_value_L2
#print axioms actual_smooth_test_direction_L2
#print axioms actual_wall_sign_smooth_test_jet
#print axioms actual_smooth_test_wall_sign_gluing
end
end LiebFiniteSpinSewing
