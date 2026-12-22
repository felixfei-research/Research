import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

/-!
The nonsmooth analytic rigidity step in the EHZ polar equality argument.
The entire complex secant proof uses the one-variable Cauchy estimate and Liouville.
No removable-singularity import or multivariable analytic API is required.
-/

noncomputable section
open Set Metric Bornology
open scoped InnerProductSpace

namespace EHZQuarterTurn

private theorem centered_cauchy_radius_bounds (z w : ℂ) (R : ℝ)
    (hR : R = 2 + ‖z‖) (hw : w ∈ sphere z R) : 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * R := by
  have hd : ‖w - z‖ = R := by
    simpa only [mem_sphere, dist_eq_norm] using hw
  have h₁ : R ≤ ‖w‖ + ‖z‖ := by
    rw [← hd]
    exact norm_sub_le _ _
  have h₂ : ‖w‖ ≤ R + ‖z‖ := by
    calc
      ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ = R + ‖z‖ := by rw [hd]
  constructor <;> linarith

/-- Equivalent one-variable Cauchy route: a quadratic-growth entire function
has an entire bounded second derivative, hence constant second derivative.
The odd secant is therefore exactly the linear part at zero. -/
theorem centered_secant_of_quadratic_growth (g : ℂ → ℂ)
    (hg : Differentiable ℂ g) (M : ℝ)
    (hM : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖g z‖ ≤ M * ‖z‖ ^ 2) :
    g 1 - g (-1) = 2 * deriv g 0 := by
  have hM0 : 0 ≤ M := by
    have h₁ : ‖g 1‖ ≤ M := by simpa using hM (1 : ℂ) (by simp)
    exact (norm_nonneg _).trans h₁
  let k : ℂ → ℂ := deriv g
  let j : ℂ → ℂ := deriv k
  have hk : Differentiable ℂ k := fun z => (hg.analyticAt z).deriv.differentiableAt
  have hj : Differentiable ℂ j := fun z => (hk.analyticAt z).deriv.differentiableAt
  have h₁ (z : ℂ) : ‖k z‖ ≤ (4 * M) * (2 + ‖z‖) := by
    let R : ℝ := 2 + ‖z‖
    have hR : 0 < R := by dsimp [R]; positivity
    have hC : ‖deriv g z‖ ≤ M * (2 * R) ^ 2 / R := by
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hg.diffContOnCl
      intro w hw
      obtain ⟨hl, hu⟩ := centered_cauchy_radius_bounds z w R rfl hw
      exact (hM w hl).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hu 2) hM0)
    change ‖deriv g z‖ ≤ (4 * M) * R
    refine hC.trans_eq ?_
    field_simp [hR.ne'] <;> ring
  have h₂ (z : ℂ) : ‖j z‖ ≤ 12 * M := by
    let R : ℝ := 2 + ‖z‖
    have hR : 0 < R := by dsimp [R]; positivity
    have hC : ‖deriv k z‖ ≤ ((12 * M) * R) / R := by
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hk.diffContOnCl
      intro w hw
      obtain ⟨_, hu⟩ := centered_cauchy_radius_bounds z w R rfl hw
      have hR2 : 2 ≤ R := by dsimp [R]; linarith [norm_nonneg z]
      have huv : 2 + ‖w‖ ≤ 3 * R := by linarith
      calc
        ‖k w‖ ≤ (4 * M) * (2 + ‖w‖) := h₁ w
        _ ≤ (4 * M) * (3 * R) := mul_le_mul_of_nonneg_left huv (by positivity)
        _ = (12 * M) * R := by ring
    refine hC.trans_eq ?_
    field_simp [hR.ne'] <;> ring
  have hb : IsBounded (Set.range j) := by
    refine isBounded_iff_forall_norm_le.2 ⟨12 * M, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact h₂ z
  have hJ (z : ℂ) : j z = j 0 := hj.apply_eq_apply_of_bounded hb z 0
  have hNeg (z : ℂ) : HasDerivAt (fun w : ℂ => -w) (-1) z :=
    (hasDerivAt_id' z).neg
  have hKD (z : ℂ) : HasDerivAt k (j z) z := (hk z).hasDerivAt
  have hKNeg (z : ℂ) : HasDerivAt (fun w : ℂ => k (-w)) (-j (-z)) z := by
    simpa only [Function.comp_def, mul_neg, mul_one] using (hKD (-z)).comp z (hNeg z)
  have hKS (z : ℂ) : HasDerivAt (fun w : ℂ => k w + k (-w)) 0 z := by
    simpa only [hJ z, hJ (-z), add_neg_cancel] using (hKD z).add (hKNeg z)
  have hKSum (z : ℂ) : k z + k (-z) = 2 * k 0 := by
    have hz := is_const_of_deriv_eq_zero (fun w => (hKS w).differentiableAt)
      (fun w => (hKS w).deriv) z 0
    simpa only [neg_zero, two_mul] using hz
  let f : ℂ → ℂ := fun w => g w - g (-w) - (2 * k 0) * w
  have hGD (z : ℂ) : HasDerivAt g (k z) z := (hg z).hasDerivAt
  have hGNeg (z : ℂ) : HasDerivAt (fun w : ℂ => g (-w)) (-k (-z)) z := by
    simpa only [Function.comp_def, mul_neg, mul_one] using (hGD (-z)).comp z (hNeg z)
  have hFD (z : ℂ) : HasDerivAt f 0 z := by
    have hlin : HasDerivAt (fun w : ℂ => (2 * k 0) * w) (2 * k 0) z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul (2 * k 0)
    simpa only [f, sub_neg_eq_add, hKSum z, sub_self] using
      ((hGD z).sub (hGNeg z)).sub hlin
  have hf := is_const_of_deriv_eq_zero (fun z => (hFD z).differentiableAt)
    (fun z => (hFD z).deriv) (1 : ℂ) 0
  dsimp only [f] at hf
  rw [neg_zero, mul_one, sub_self, mul_zero, sub_zero] at hf
  change g 1 - g (-1) - 2 * deriv g 0 = 0 at hf
  exact sub_eq_zero.mp hf

section ComplexDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

private theorem bound_of_real_quadratic_homogeneity
    (F : E → ℂ) (hF : Continuous F)
    (hHom : ∀ (r : ℝ) x, F (r • x) = (r : ℂ) ^ 2 * F x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ 2 := by
  have hF0 : F 0 = 0 := by simpa using hHom 0 (0 : E)
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 (hF.continuousAt (x := (0 : E)))
    1 zero_lt_one
  let d : ℝ := ε / 2
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨(d ^ 2)⁻¹, by positivity, ?_⟩
  intro x
  let r : ℝ := d / (1 + ‖x‖)
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hr : 0 < r := div_pos hd hx
  have hrd : r * (1 + ‖x‖) = d := div_mul_cancel₀ d hx.ne'
  have hX : dist (r • x) (0 : E) < ε := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    calc
      r * ‖x‖ ≤ r * (1 + ‖x‖) := mul_le_mul_of_nonneg_left (by linarith) hr.le
      _ = d := hrd
      _ < ε := by dsimp [d]; linarith
  have hVal : ‖F (r • x)‖ ≤ 1 := by
    have hv := hball hX
    rw [hF0, dist_zero_right] at hv
    exact hv.le
  have hPow : r ^ 2 * ‖F x‖ ≤ 1 := by
    rw [hHom r x, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le] at hVal
    exact hVal
  calc
    ‖F x‖ = (r ^ 2)⁻¹ * (r ^ 2 * ‖F x‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]
    _ ≤ (r ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = (d ^ 2)⁻¹ * (1 + ‖x‖) ^ 2 := by
      dsimp [r]
      rw [mul_one, div_pow, inv_div, div_eq_mul_inv, mul_comm]

/-- An even complex-differentiable map of quadratic growth has a symmetric
bilinear directional derivative. Real degree-two homogeneity supplies the
growth bound in the concrete Minty application. -/
theorem symmetric_directional_derivative
    (F : E → ℂ) (hF : Differentiable ℂ F)
    (hHom : ∀ (r : ℝ) x, F (r • x) = (r : ℂ) ^ 2 * F x)
    (hEven : ∀ x, F (-x) = F x) :
    ∀ x y : E, fderiv ℂ F x y = fderiv ℂ F y x := by
  obtain ⟨C, hC, hGrowth⟩ := bound_of_real_quadratic_homogeneity F hF.continuous hHom
  have hLine (x y : E) : F (x + y) - F (x - y) = 2 * fderiv ℂ F x y := by
    let L : ℂ → E := fun z => z • y + x
    let g : ℂ → ℂ := F ∘ L
    have hL : HasDerivAt L y 0 := by
      simpa [L] using ((hasDerivAt_id' (0 : ℂ)).smul_const y).add_const x
    have hg : Differentiable ℂ g := hF.comp ((differentiable_id.smul_const y).add_const x)
    have hd : HasFDerivAt F (fderiv ℂ F x) (L 0) := by
      simpa [L] using (hF x).hasFDerivAt
    have hg0 : deriv g 0 = fderiv ℂ F x y := (hd.comp_hasDerivAt 0 hL).deriv
    let B : ℝ := 1 + ‖x‖ + ‖y‖
    have hG (z : ℂ) (hz : 1 ≤ ‖z‖) : ‖g z‖ ≤ (C * B ^ 2) * ‖z‖ ^ 2 := by
      have hB0 : 0 ≤ 1 + ‖x‖ := by positivity
      have hb : 1 + ‖L z‖ ≤ B * ‖z‖ := by
        calc
          1 + ‖L z‖ ≤ 1 + (‖z • y‖ + ‖x‖) := add_le_add_left (norm_add_le _ _) 1
          _ = (1 + ‖x‖) + ‖y‖ * ‖z‖ := by rw [norm_smul]; ring
          _ ≤ (1 + ‖x‖) * ‖z‖ + ‖y‖ * ‖z‖ := by
            have he := mul_le_mul_of_nonneg_left hz hB0
            rw [mul_one] at he
            exact add_le_add_right he _
          _ = B * ‖z‖ := by dsimp [B]; ring
      calc
        ‖g z‖ ≤ C * (1 + ‖L z‖) ^ 2 := hGrowth (L z)
        _ ≤ C * (B * ‖z‖) ^ 2 := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2) hC
        _ = (C * B ^ 2) * ‖z‖ ^ 2 := by ring
    have hs := centered_secant_of_quadratic_growth g hg (C * B ^ 2) hG
    rw [hg0] at hs
    simpa [g, L, Function.comp_def, sub_eq_add_neg, add_comm] using hs
  intro x y
  have a := hLine x y
  have b := hLine y x
  have neg_sub : y - x = -(x - y) := by abel
  rw [add_comm y x, neg_sub, hEven] at b
  apply (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0))
  exact a.symm.trans b

end ComplexDomain

section Minty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The real functional represented by a complex Hilbert vector. -/
def realFunctional (v : E) : E →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)

private theorem complexCast_smul (r : ℝ) (x : E) :
    (r : ℂ) • x = r • x := by
  exact algebraMap_smul ℂ r x

private theorem complex_inner_smul_left_explicit (r : ℂ) (x y : E) :
    ⟪r • x, y⟫_ℂ = star r * ⟪x, y⟫_ℂ := by
  simpa only [starRingEnd_apply] using (inner_smul_left (𝕜 := ℂ) x y r)

private theorem complex_inner_left_real_mul (r : ℝ) (x y : E) :
    ⟪r • x, y⟫_ℂ = (r : ℂ) * ⟪x, y⟫_ℂ := by
  have hstar : star (r : ℂ) = (r : ℂ) := by
    simpa only [starRingEnd_apply] using (Complex.conj_ofReal r)
  calc
    _ = ⟪(r : ℂ) • x, y⟫_ℂ :=
      congrArg (fun v : E => ⟪v, y⟫_ℂ) (complexCast_smul r x).symm
    _ = star (r : ℂ) * ⟪x, y⟫_ℂ := complex_inner_smul_left_explicit (r : ℂ) x y
    _ = _ := congrArg (fun c : ℂ => c * ⟪x, y⟫_ℂ) hstar

private theorem complex_inner_right_real_value (r : ℝ) (x y : E) :
    ⟪x, r • y⟫_ℂ = r • ⟪x, y⟫_ℂ := by
  calc
    _ = ⟪x, (r : ℂ) • y⟫_ℂ :=
      congrArg (fun v : E => ⟪x, v⟫_ℂ) (complexCast_smul r y).symm
    _ = (r : ℂ) * ⟪x, y⟫_ℂ := inner_smul_right (𝕜 := ℂ) x y (r : ℂ)
    _ = _ := Complex.real_smul.symm

private theorem complex_inner_left_real_re (r : ℝ) (x y : E) :
    (⟪r • x, y⟫_ℂ).re = r * (⟪x, y⟫_ℂ).re := by
  have h := congrArg Complex.re (complex_inner_left_real_mul r x y)
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

/-- The inverse rotation law for the centered real gradient forces the gradient
to be real-linear, with a symmetric complex bilinear derivative potential.
No hypothesis on differentiability of the centered gradient is needed. -/
theorem centered_gradient_linear_of_quarter_covariance
    (ψ : E → ℝ) (Q : E → E) (u : ℂ) (hu : u * u = Complex.I)
    (hGrad : ∀ x, HasFDerivAt ψ (realFunctional (Q x)) x)
    (hHom : ∀ (r : ℝ) x, ψ (r • x) = r ^ 2 * ψ x)
    (hTwist : ∀ x, Q (u • x) = star u • Q x) :
    ∃ B : E →ₗ[ℝ] E, (∀ x, B x = Q x) ∧
      (∀ x y, ⟪B x, y⟫_ℂ = ⟪B y, x⟫_ℂ) ∧
      (∀ x, B (Complex.I • x) = (-Complex.I) • B x) := by
  let U : E →L[ℝ] E := (u • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  let K : ℝ →L[ℝ] ℂ :=
    ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp Complex.ofRealCLM
  let F : E → ℂ := fun x => (ψ x : ℂ) - Complex.I * (ψ (u • x) : ℂ)
  have hInner (x y : E) : ⟪Q (u • x), u • y⟫_ℂ = Complex.I * ⟪Q x, y⟫_ℂ := by
    calc
      _ = ⟪star u • Q x, u • y⟫_ℂ :=
        congrArg (fun v : E => ⟪v, u • y⟫_ℂ) (hTwist x)
      _ = star (star u) * ⟪Q x, u • y⟫_ℂ :=
        complex_inner_smul_left_explicit (star u) (Q x) (u • y)
      _ = u * (u * ⟪Q x, y⟫_ℂ) := by
        rw [star_star, inner_smul_right (𝕜 := ℂ) (Q x) y u]
      _ = _ := by rw [← mul_assoc, hu]
  have hD (x : E) : HasFDerivAt F (innerSL ℂ (Q x)) x := by
    let D : E →L[ℝ] ℂ := (innerSL ℂ (Q x)).restrictScalars ℝ
    have hc : (realFunctional (Q (u • x))).comp U = -(Complex.imCLM.comp D) := by
      apply ContinuousLinearMap.ext
      intro y
      change (⟪Q (u • x), u • y⟫_ℂ).re = -(⟪Q x, y⟫_ℂ).im
      rw [hInner, Complex.mul_re]
      simp
    have hψu : HasFDerivAt (fun y : E => ψ (u • y)) (-(Complex.imCLM.comp D)) x := by
      rw [← hc]
      exact (hGrad (u • x)).comp x U.hasFDerivAt
    have hφ : Complex.ofRealCLM.comp (realFunctional (Q x)) -
        K.comp (-(Complex.imCLM.comp D)) = D := by
      apply ContinuousLinearMap.ext
      intro y
      let z : ℂ := ⟪Q x, y⟫_ℂ
      change (z.re : ℂ) - Complex.I * (↑(-z.im) : ℂ) = z
      rw [Complex.ofReal_neg, mul_neg, sub_neg_eq_add, mul_comm Complex.I]
      exact Complex.re_add_im z
    have hReal := (Complex.ofRealCLM.hasFDerivAt.comp x (hGrad x)).sub
      (K.hasFDerivAt.comp x hψu)
    rw [hφ] at hReal
    exact hasFDerivAt_of_restrictScalars ℝ hReal rfl
  have hF : Differentiable ℂ F := fun x => (hD x).differentiableAt
  have hFH (r : ℝ) (x : E) : F (r • x) = (r : ℂ) ^ 2 * F x := by
    have hcomm : u • (r • x) = r • (u • x) := by
      rw [← complexCast_smul r x, ← complexCast_smul r (u • x), smul_smul, smul_smul, mul_comm u]
    dsimp only [F]
    rw [hcomm, hHom r x, hHom r (u • x)]
    push_cast
    ring
  have hFE (x : E) : F (-x) = F x := by simpa using hFH (-1) x
  have hDir (x y : E) : ⟪Q x, y⟫_ℂ = ⟪Q y, x⟫_ℂ := by
    have hi := symmetric_directional_derivative F hF hFH hFE x y
    rw [(hD x).fderiv, (hD y).fderiv] at hi
    exact hi
  have hAdd (x y : E) : Q (x + y) = Q x + Q y := by
    apply (innerSL_inj (𝕜 := ℂ)).mp
    apply ContinuousLinearMap.ext
    intro z
    simp only [innerSL_apply, inner_add_left]
    rw [hDir (x + y) z, inner_add_right, hDir z x, hDir z y]
  have hScale (r : ℝ) (x : E) : Q (r • x) = r • Q x := by
    apply (innerSL_inj (𝕜 := ℂ)).mp
    apply ContinuousLinearMap.ext
    intro z
    simp only [innerSL_apply]
    calc
      ⟪Q (r • x), z⟫_ℂ = ⟪Q z, r • x⟫_ℂ := hDir _ _
      _ = r • ⟪Q z, x⟫_ℂ := complex_inner_right_real_value r (Q z) x
      _ = r • ⟪Q x, z⟫_ℂ := by rw [hDir z x]
      _ = ⟪r • Q x, z⟫_ℂ := (Complex.real_smul (x := r) (z := ⟪Q x, z⟫_ℂ)).trans
        (complex_inner_left_real_mul r (Q x) z).symm
  have hAnti (x : E) : Q (Complex.I • x) = (-Complex.I) • Q x := by
    apply (innerSL_inj (𝕜 := ℂ)).mp
    apply ContinuousLinearMap.ext
    intro z
    simp only [innerSL_apply]
    have hStar : star (-Complex.I) = Complex.I := by simp [Complex.star_def, Complex.conj_I]
    calc
      ⟪Q (Complex.I • x), z⟫_ℂ = ⟪Q z, Complex.I • x⟫_ℂ := hDir _ _
      _ = Complex.I * ⟪Q z, x⟫_ℂ := inner_smul_right _ _ _
      _ = Complex.I * ⟪Q x, z⟫_ℂ :=
        congrArg (fun w : ℂ => Complex.I * w) (hDir z x)
      _ = star (-Complex.I) * ⟪Q x, z⟫_ℂ :=
        congrArg (fun w : ℂ => w * ⟪Q x, z⟫_ℂ) hStar.symm
      _ = ⟪(-Complex.I) • Q x, z⟫_ℂ :=
        (complex_inner_smul_left_explicit (-Complex.I) (Q x) z).symm
  let B : E →ₗ[ℝ] E :=
    { toFun := Q
      map_add' := hAdd
      map_smul' := hScale }
  exact ⟨B, fun _ => rfl, hDir, hAnti⟩

/-- The \(\pi/4\) Minty rotation is multiplication by \(a(1+i)\). -/
def quarterMultiplier (a : ℝ) : ℂ := (a : ℂ) * (1 + Complex.I)

private theorem quarterMultiplier_sq (a : ℝ) (ha : 2 * a ^ 2 = 1) :
    quarterMultiplier a * quarterMultiplier a = Complex.I := by
  have hC : (2 : ℂ) * (a : ℂ) ^ 2 = 1 := by exact_mod_cast ha
  unfold quarterMultiplier
  calc
    ((a : ℂ) * (1 + Complex.I)) * ((a : ℂ) * (1 + Complex.I)) =
        (a : ℂ) ^ 2 * (1 + 2 * Complex.I + Complex.I * Complex.I) := by ring
    _ = ((2 : ℂ) * (a : ℂ) ^ 2) * Complex.I := by rw [Complex.I_mul_I]; ring
    _ = Complex.I := by rw [hC, one_mul]

/-- The exact Minty potential rigidity step used in the EHZ equality proof:
under the quarter-turn law and differentiability of the *potential*, the
proximal field is linear, its real bilinear form is symmetric, and the
anticommutator and quadratic potential identities hold everywhere. -/
theorem minty_quarter_turn_rigidity
    (Φ : E → ℝ) (P : E → E) (a : ℝ) (ha : 2 * a ^ 2 = 1)
    (hGrad : ∀ x, HasFDerivAt Φ (realFunctional (P x)) x)
    (hHom : ∀ (r : ℝ) x, Φ (r • x) = r ^ 2 * Φ x)
    (hRot : ∀ x, P (quarterMultiplier a • x) =
      a • P x + a • (Complex.I • (x - P x))) :
    ∃ A : E →ₗ[ℝ] E, (∀ x, P x = A x) ∧
      (∀ x y, (⟪A x, y⟫_ℂ).re = (⟪A y, x⟫_ℂ).re) ∧
      (∀ x, A (Complex.I • x) + Complex.I • A x = Complex.I • x) ∧
      (∀ x, Φ x = (⟪A x, x⟫_ℂ).re / 2) := by
  let Q : E → E := fun x => P x - (1 / 2 : ℝ) • x
  let ψ : E → ℝ := fun x => Φ x - (1 / 4 : ℝ) * ‖x‖ ^ 2
  have hNorm (x : E) : HasFDerivAt (fun y : E => ‖y‖ ^ 2) ((2 : ℝ) • realFunctional x) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have he : (fun y : E => ‖x + y‖ ^ 2 - ‖x‖ ^ 2 -
          ((2 : ℝ) • realFunctional x) y) = (fun y : E => ‖y‖ ^ (2 : ℕ)) := by
      funext y
      change ‖x + y‖ ^ 2 - ‖x‖ ^ 2 - 2 * (⟪x, y⟫_ℂ).re = ‖y‖ ^ 2
      have hAddSq : ‖x + y‖ ^ (2 : ℕ) =
          ‖x‖ ^ (2 : ℕ) + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ (2 : ℕ) := by
        simpa only [RCLike.re_to_complex] using (@norm_add_sq ℂ _ _ _ _ x y)
      rw [hAddSq]
      ring
    rw [he]
    exact Asymptotics.isLittleO_norm_pow_id (n := 2) (by decide)
  have hψ (x : E) : HasFDerivAt ψ (realFunctional (Q x)) x := by
    have hn : HasFDerivAt (fun y : E => (1 / 4 : ℝ) * ‖y‖ ^ 2)
        ((1 / 4 : ℝ) • ((2 : ℝ) • realFunctional x)) x := by
      simpa only [smul_eq_mul] using (hNorm x).const_smul (1 / 4 : ℝ)
    have he : realFunctional (P x) - (1 / 4 : ℝ) • ((2 : ℝ) • realFunctional x) =
        realFunctional (Q x) := by
      apply ContinuousLinearMap.ext
      intro y
      change (⟪P x, y⟫_ℂ).re - (1 / 4 : ℝ) * (2 * (⟪x, y⟫_ℂ).re) =
        (⟪P x - (1 / 2 : ℝ) • x, y⟫_ℂ).re
      rw [inner_sub_left, Complex.sub_re, complex_inner_left_real_re]
      ring
    have hd := (hGrad x).sub hn
    rw [he] at hd
    exact hd
  have hψHom (r : ℝ) (x : E) : ψ (r • x) = r ^ 2 * ψ x := by
    dsimp only [ψ]
    rw [hHom, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  let u := quarterMultiplier a
  have hstar : star u = (a : ℂ) * (1 - Complex.I) := by
    simp [u, quarterMultiplier, Complex.star_def, Complex.conj_I, sub_eq_add_neg]
  have hTwist (x : E) : Q (u • x) = star u • Q x := by
    change P (quarterMultiplier a • x) - (1 / 2 : ℝ) • (u • x) =
      star u • (P x - (1 / 2 : ℝ) • x)
    rw [hRot, hstar]
    simp only [← complexCast_smul, smul_sub, smul_smul]
    dsimp only [u, quarterMultiplier]
    push_cast
    module
  obtain ⟨B, hB, hSym, hAnti⟩ :=
    centered_gradient_linear_of_quarter_covariance ψ Q u (quarterMultiplier_sq a ha) hψ hψHom hTwist
  let A : E →ₗ[ℝ] E := B + (1 / 2 : ℝ) • LinearMap.id
  have hA (x : E) : A x = P x := by
    change B x + (1 / 2 : ℝ) • x = P x
    rw [hB]
    exact sub_add_cancel _ _
  refine ⟨A, fun x => (hA x).symm, ?_, ?_, ?_⟩
  · intro x y
    change (⟪B x + (1 / 2 : ℝ) • x, y⟫_ℂ).re =
      (⟪B y + (1 / 2 : ℝ) • y, x⟫_ℂ).re
    have hxy : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by
      simpa only [RCLike.re_to_complex] using (inner_re_symm (𝕜 := ℂ) x y)
    simp only [inner_add_left, Complex.add_re, complex_inner_left_real_re, hSym x y, hxy]
  · intro x
    change (B (Complex.I • x) + (1 / 2 : ℝ) • (Complex.I • x)) +
      Complex.I • (B x + (1 / 2 : ℝ) • x) = Complex.I • x
    rw [hAnti]
    simp only [← complexCast_smul, smul_add, smul_smul]
    push_cast
    module
  · intro x
    let L : ℝ → E := fun r => r • x
    have hL : HasDerivAt L x 1 := by
      simpa [L] using (hasDerivAt_id' (1 : ℝ)).smul_const x
    have hGrad1 : HasFDerivAt Φ (realFunctional (P x)) (L 1) := by
      simpa [L] using hGrad x
    have hEuler₁ : HasDerivAt (fun r : ℝ => Φ (r • x)) (⟪P x, x⟫_ℂ).re 1 :=
      hGrad1.comp_hasDerivAt 1 hL
    have eqPoly : (fun r : ℝ => Φ (r • x)) = fun r : ℝ => r ^ 2 * Φ x :=
      funext fun r => hHom r x
    have hEuler₂ : HasDerivAt (fun r : ℝ => Φ (r • x)) (2 * Φ x) 1 := by
      rw [eqPoly]
      simpa using ((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const (Φ x)
    have hEuler : 2 * Φ x = (⟪P x, x⟫_ℂ).re := hEuler₂.deriv.symm.trans hEuler₁.deriv
    rw [hA]
    linarith

end Minty

end EHZQuarterTurn

#print axioms EHZQuarterTurn.centered_secant_of_quadratic_growth
#print axioms EHZQuarterTurn.symmetric_directional_derivative
#print axioms EHZQuarterTurn.centered_gradient_linear_of_quarter_covariance
#print axioms EHZQuarterTurn.minty_quarter_turn_rigidity
