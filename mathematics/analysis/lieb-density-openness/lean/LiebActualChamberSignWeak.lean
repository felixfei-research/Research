import LiebActualChamberSignStrong

/-! The chamber sign product has the represented weak derivatives:
the classical-product-valued smooth multiplier transforms the actual
test pairs, and the strong closed tested graph passes to the limiting
discontinuous sign. This is the analytic gluing argument in Lemma 3.
The test closure is stated as the exact multiplication identity, not
as an assumed sign isometry. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
noncomputable section
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
set_option maxHeartbeats 1600000

def ActualScalarWeakPair {X T : Type*} [MeasurableSpace X]
    (μ : Measure X) {d : ℕ} (g : T→X→ℝ) (dg : Fin d→T→X→ℝ)
    (V : X→ℝ) (W : Fin d→X→ℝ) : Prop :=
  ∀ j φ,(∫ x,dg j φ x*V x ∂μ)+(∫ x,g φ x*W j x ∂μ)=0

theorem actual_real_L2_inner_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f g : X→ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f,hg.toLp g⟫=(∫ x,f x*g x ∂μ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]
  simp [mul_comm]

theorem actual_scalar_weak_product_from_test_multiplication
    {X T : Type*} [MeasurableSpace X] (μ : Measure X) {d : ℕ}
    (g : T→X→ℝ) (dg : Fin d→T→X→ℝ)
    (hg : ∀ φ,MemLp (g φ) 2 μ) (hdg : ∀ j φ,MemLp (dg j φ) 2 μ)
    (V : X→ℝ) (W : Fin d→X→ℝ) (hV : MemLp V 2 μ) (hW : ∀ j,MemLp (W j) 2 μ)
    (B : X→ℝ) (C : Fin d→X→ℝ)
    (hF : MemLp (fun x=>B x*V x) 2 μ)
    (hG : ∀ j,MemLp (fun x=>B x*W j x+C j x*V x) 2 μ)
    (hWeak : ActualScalarWeakPair μ g dg V W)
    (hTest : ∀ j φ,∃ ψ, (∀ x,g ψ x=B x*g φ x) ∧
      (∀ x,dg j ψ x=B x*dg j φ x+C j x*g φ x)) :
    ActualScalarWeakPair μ g dg (fun x=>B x*V x) (fun j x=>B x*W j x+C j x*V x) := by
  intro j φ
  obtain ⟨ψ,hψ,hDψ⟩ := hTest j φ
  have h := hWeak j ψ
  have hI1 : Integrable (fun x=>dg j ψ x*V x) μ := (hdg j ψ).integrable_mul hV
  have hI2 : Integrable (fun x=>g ψ x*W j x) μ := (hg ψ).integrable_mul (hW j)
  have hI3 : Integrable (fun x=>dg j φ x*(B x*V x)) μ := (hdg j φ).integrable_mul hF
  have hI4 : Integrable (fun x=>g φ x*(B x*W j x+C j x*V x)) μ := (hg φ).integrable_mul (hG j)
  rw [←integral_add hI1 hI2] at h
  rw [←integral_add hI3 hI4]
  convert h using 1
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hψ x,hDψ x]
  ring

theorem actual_scalar_weak_pair_strong_limit
    {X T : Type*} [MeasurableSpace X] (μ : Measure X) {d : ℕ}
    (g : T→X→ℝ) (dg : Fin d→T→X→ℝ)
    (hg : ∀ φ,MemLp (g φ) 2 μ) (hdg : ∀ j φ,MemLp (dg j φ) 2 μ)
    (V : ℕ→X→ℝ) (W : ℕ→Fin d→X→ℝ)
    (v : X→ℝ) (w : Fin d→X→ℝ)
    (hV : ∀ n,MemLp (V n) 2 μ) (hW : ∀ n j,MemLp (W n j) 2 μ)
    (hv : MemLp v 2 μ) (hw : ∀ j,MemLp (w j) 2 μ)
    (hVal : Tendsto (fun n=>∫ x,(V n x-v x)^2 ∂μ) atTop (𝓝 0))
    (hDer : ∀ j,Tendsto (fun n=>∫ x,(W n j x-w j x)^2 ∂μ) atTop (𝓝 0))
    (hWeak : ∀ n,ActualScalarWeakPair μ g dg (V n) (W n)) :
    ActualScalarWeakPair μ g dg v w := by
  let gL (φ : T) := (hg φ).toLp (g φ)
  let dgL (j : Fin d) (φ : T) := (hdg j φ).toLp (dg j φ)
  let VL (n : ℕ) := (hV n).toLp (V n)
  let WL (n : ℕ) (j : Fin d) := (hW n j).toLp (W n j)
  let vL := hv.toLp v
  let wL (j : Fin d) := (hw j).toLp (w j)
  have hVL : Tendsto VL atTop (𝓝 vL) := actual_toLp_strong_from_squared_integral μ V v hV hv
    (by simpa only [Real.norm_eq_abs,sq_abs] using hVal)
  have hWL (j) : Tendsto (fun n=>WL n j) atTop (𝓝 (wL j)) :=
    actual_toLp_strong_from_squared_integral μ (fun n=>W n j) (w j) (fun n=>hW n j) (hw j)
      (by simpa only [Real.norm_eq_abs,sq_abs] using hDer j)
  have hPair (n j φ) : ⟪dgL j φ,VL n⟫+⟪gL φ,WL n j⟫=0 := by
    unfold dgL gL VL WL
    rw [actual_real_L2_inner_integral μ (dg j φ) (V n) (hdg j φ) (hV n),
      actual_real_L2_inner_integral μ (g φ) (W n j) (hg φ) (hW n j)]
    exact hWeak n j φ
  have h := actual_weak_sobolev_strong_graph_limit μ gL dgL VL WL vL wL hVL hWL hPair
  intro j φ
  have hr := h j φ
  unfold gL dgL vL wL at hr
  rw [actual_real_L2_inner_integral μ (dg j φ) v (hdg j φ) hv,
    actual_real_L2_inner_integral μ (g φ) (w j) (hg φ) (hw j)] at hr
  exact hr

theorem actual_wall_sign_squared_isometry
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u V : X→ℝ) (hZero : ∀ᵐ x ∂μ,u x=0→V x=0) :
    (∫ x,(literalWallSign (u x)*V x)^2 ∂μ)=∫ x,(V x)^2 ∂μ := by
  apply integral_congr_ae
  filter_upwards [hZero] with x hx
  by_cases h:u x=0
  · rw [hx h,mul_zero]
  · have hs := actual_wall_sign_abs_one h
    rw [mul_pow,←sq_abs (literalWallSign (u x)),hs,one_pow,one_mul]

theorem actual_wall_sign_weak_gluing
    {X T : Type*} [MeasurableSpace X] (μ : Measure X) {d : ℕ}
    (g : T→X→ℝ) (dg : Fin d→T→X→ℝ)
    (hg : ∀ φ,MemLp (g φ) 2 μ) (hdg : ∀ j φ,MemLp (dg j φ) 2 μ)
    (u V : X→ℝ) (W : Fin d→X→ℝ) (c : Fin d→ℝ)
    (hu : Measurable u) (hV : Measurable V) (hW : ∀ j,Measurable (W j))
    (hVI : Integrable (fun x=>(V x)^2) μ) (hWI : ∀ j,Integrable (fun x=>(W j x)^2) μ)
    (hRatio : Integrable (fun x=>(V x/u x)^2) μ)
    (hZero : ∀ᵐ x ∂μ,u x=0→V x=0)
    (hWZero : ∀ j,∀ᵐ x ∂μ,u x=0→W j x=0)
    (hWeak : ActualScalarWeakPair μ g dg V W)
    (ε : ℕ→ℝ) (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0))
    (hTest : ∀ n j φ,∃ ψ,
      (∀ x,g ψ x=regularizedWallSign (ε n) (u x)*g φ x) ∧
      (∀ x,dg j ψ x=regularizedWallSign (ε n) (u x)*dg j φ x+
        (c j*regularizedWallSignJet (ε n) (u x))*g φ x)) :
    let v (x : X) := literalWallSign (u x)*V x
    let w (j : Fin d) (x : X) := literalWallSign (u x)*W j x
    MemLp v 2 μ ∧ (∀ j,MemLp (w j) 2 μ) ∧ ActualScalarWeakPair μ g dg v w ∧
    (∫ x,(v x)^2 ∂μ)=∫ x,(V x)^2 ∂μ ∧
    (∀ j,(∫ x,(w j x)^2 ∂μ)=∫ x,(W j x)^2 ∂μ) := by
  dsimp only
  let B (n : ℕ) (x : X) := regularizedWallSign (ε n) (u x)
  let C (n : ℕ) (j : Fin d) (x : X) := c j*regularizedWallSignJet (ε n) (u x)
  let U (n : ℕ) (x : X) := B n x*V x
  let DU (n : ℕ) (j : Fin d) (x : X) := B n x*W j x+C n j x*V x
  let v (x : X) := literalWallSign (u x)*V x
  let w (j : Fin d) (x : X) := literalWallSign (u x)*W j x
  have hBM (n) : Measurable (B n) :=
    hu.div (Real.continuous_sqrt.measurable.comp ((hu.pow_const 2).add_const ((ε n)^2)))
  have hCM (n j) : Measurable (C n j) := by
    have hJ : Measurable (fun x=>regularizedWallSignJet (ε n) (u x)) :=
      measurable_const.div ((Real.continuous_sqrt.measurable.comp ((hu.pow_const 2).add_const ((ε n)^2))).pow_const 3)
    exact hJ.const_mul _
  have hbM : Measurable (fun x=>literalWallSign (u x)) := hu.div (continuous_abs.measurable.comp hu)
  obtain ⟨hUI,hvI,hUL⟩ := actual_wall_sign_multiplier_L2 μ u V hu hV hVI ε hε hεL
  have hDer (j) := actual_wall_sign_gradient_L2 μ u V (W j) (c j) hu hV (hW j)
    hRatio (hWI j) hZero ε hε hεL
  have hU (n) : MemLp (U n) 2 μ :=
    (memLp_two_iff_integrable_sq ((hBM n).mul hV).aestronglyMeasurable).mpr (hUI n)
  have hDU (n j) : MemLp (DU n j) 2 μ :=
    (memLp_two_iff_integrable_sq (((hBM n).mul (hW j)).add ((hCM n j).mul hV)).aestronglyMeasurable).mpr ((hDer j).1 n)
  have hv : MemLp v 2 μ := (memLp_two_iff_integrable_sq (hbM.mul hV).aestronglyMeasurable).mpr hvI
  have hw (j) : MemLp (w j) 2 μ :=
    (memLp_two_iff_integrable_sq (hbM.mul (hW j)).aestronglyMeasurable).mpr (hDer j).2.1
  have hVlp : MemLp V 2 μ := (memLp_two_iff_integrable_sq hV.aestronglyMeasurable).mpr hVI
  have hWlp (j) : MemLp (W j) 2 μ := (memLp_two_iff_integrable_sq (hW j).aestronglyMeasurable).mpr (hWI j)
  have hUweak (n) := actual_scalar_weak_product_from_test_multiplication μ g dg hg hdg V W hVlp hWlp (B n)
    (C n) (hU n) (hDU n) hWeak (hTest n)
  refine ⟨hv,hw,actual_scalar_weak_pair_strong_limit μ g dg hg hdg U DU v w hU hDU hv hw hUL
    (fun j=>(hDer j).2.2) hUweak,actual_wall_sign_squared_isometry μ u V hZero,
    fun j=>actual_wall_sign_squared_isometry μ u (W j) (hWZero j)⟩

#print axioms actual_real_L2_inner_integral
#print axioms actual_scalar_weak_product_from_test_multiplication
#print axioms actual_scalar_weak_pair_strong_limit
#print axioms actual_wall_sign_squared_isometry
#print axioms actual_wall_sign_weak_gluing
end
end LiebFiniteSpinSewing
