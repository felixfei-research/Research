import FBMFastLikelihood
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
One-coordinate likelihood of the actual slow endpoint regression.
After the normalized innovation is independent of the other endpoint
coordinates, its new endpoint factor is N(mean,1-m) relative to N(0,1).
The squared-likelihood profile is evaluated by completing the square;
the actual small regression variance gives its required second moment.
-/

noncomputable section
set_option maxHeartbeats 750000
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveHurstFBM

def shiftedNormalLikelihood (a v y : ℝ) : ℝ :=
  (Real.sqrt v)⁻¹ * Real.exp (y^2/2 - (y-a)^2/(2*v))

theorem shiftedNormalLikelihood_pos (a : ℝ) {v : ℝ} (hv : 0 < v) (y : ℝ) :
    0 < shiftedNormalLikelihood a v y :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.2 hv)) (Real.exp_pos _)

theorem measurable_shiftedNormalLikelihood_apply {A : Type*} [MeasurableSpace A]
    {f g : A → ℝ} (hf : Measurable f) (hg : Measurable g) (v : ℝ) :
    Measurable (fun x ↦ shiftedNormalLikelihood (f x) v (g x)) := by
  unfold shiftedNormalLikelihood
  exact (((hg.pow_const 2).div_const 2).sub (((hg.sub hf).pow_const 2).div_const (2*v))).exp.const_mul _

theorem measurable_shiftedNormalLikelihood (v : ℝ) :
    Measurable (fun z : ℝ × ℝ ↦ shiftedNormalLikelihood z.1 v z.2) :=
  measurable_shiftedNormalLikelihood_apply measurable_fst measurable_snd v

theorem measurable_shiftedNormalLikelihood_const (a v : ℝ) :
    Measurable (shiftedNormalLikelihood a v) :=
  measurable_shiftedNormalLikelihood_apply (f := fun _ : ℝ ↦ a) (g := id)
    measurable_const measurable_id v

private theorem pdfReal_shiftedNormalLikelihood (a : ℝ) {v : ℝ} (hv : 0 < v) (y : ℝ) :
    gaussianPDFReal 0 1 y * shiftedNormalLikelihood a v y =
      gaussianPDFReal a ⟨v,hv.le⟩ y := by
  simp only [gaussianPDFReal, shiftedNormalLikelihood, NNReal.coe_one, NNReal.coe_mk, mul_one,
    sub_zero, Real.sqrt_mul (show 0 ≤ 2*Real.pi from by positivity)]
  rw [mul_inv_rev,mul_mul_mul_comm,← Real.exp_add]
  have he : -y^2/2 + (y^2/2 - (y-a)^2/(2*v)) = -(y-a)^2/(2*v) := by ring
  rw [he,mul_comm (Real.sqrt (2*Real.pi))⁻¹]

theorem shiftedNormalLikelihood_withDensity (a : ℝ) {v : ℝ} (hv : 0 < v) :
    (gaussianReal 0 1).withDensity (fun y ↦ ENNReal.ofReal (shiftedNormalLikelihood a v y)) =
      gaussianReal a ⟨v,hv.le⟩ := by
  have h₀ : (⟨v,hv.le⟩ : ℝ≥0) ≠ 0 := fun h ↦ hv.ne' (congrArg NNReal.toReal h)
  have hm : Measurable (shiftedNormalLikelihood a v) := measurable_shiftedNormalLikelihood_const a v
  let u (y : ℝ) := ENNReal.ofReal (shiftedNormalLikelihood a v y)
  have hu : Measurable u := hm.ennreal_ofReal
  have hL : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hR : gaussianReal a ⟨v,hv.le⟩ = volume.withDensity (gaussianPDF a ⟨v,hv.le⟩) :=
    gaussianReal_of_var_ne_zero a h₀
  have he : gaussianPDF 0 1 * u = gaussianPDF a ⟨v,hv.le⟩ := by
    funext y
    change ENNReal.ofReal (gaussianPDFReal 0 1 y) * ENNReal.ofReal (shiftedNormalLikelihood a v y) =
      ENNReal.ofReal (gaussianPDFReal a ⟨v,hv.le⟩ y)
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y),pdfReal_shiftedNormalLikelihood a hv]
  change (gaussianReal 0 1).withDensity u = gaussianReal a ⟨v,hv.le⟩
  rw [hL,hR,← withDensity_mul volume (measurable_gaussianPDF 0 1) hu,he]

def slowSquarePrefactor (v : ℝ) : ℝ :=
  ((Real.sqrt (2*Real.pi))⁻¹ * v⁻¹) * Real.sqrt (Real.pi / ((2-v)/(2*v)))

theorem slowSquarePrefactor_pos {v : ℝ} (hv : 0 < v) (h₂ : v < 2) :
    0 < slowSquarePrefactor v := by
  unfold slowSquarePrefactor
  exact mul_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.2 (by positivity))) (inv_pos.mpr hv))
    (Real.sqrt_pos.2 (div_pos Real.pi_pos (div_pos (sub_pos.mpr h₂) (by positivity))))

/-- The exact conditional second moment before integrating the random mean. -/
theorem integral_shiftedNormalLikelihood_sq (a : ℝ) {v : ℝ} (hv : 0 < v) (h₂ : v < 2) :
    (∫ y, shiftedNormalLikelihood a v y ^ 2 ∂(gaussianReal 0 1)) =
      slowSquarePrefactor v * Real.exp (a^2/(2-v)) := by
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  let c : ℝ := (Real.sqrt (2*Real.pi))⁻¹ * v⁻¹
  let b : ℝ := (2-v)/(2*v)
  let d : ℝ := 2*a/(2-v)
  have hphase (y : ℝ) :
      -y^2/2 + (y^2/2-(y-a)^2/(2*v))*2 = a^2/(2-v) - b*(y-d)^2 := by
    dsimp [b,d]
    field_simp [hv.ne',(sub_pos.mpr h₂).ne'] <;> ring
  have he : (fun y ↦ gaussianPDFReal 0 1 y • shiftedNormalLikelihood a v y ^ 2) =
      (fun y ↦ (c*Real.exp (a^2/(2-v))) * Real.exp (-b*(y-d)^2)) := by
    funext y
    simp only [smul_eq_mul,gaussianPDFReal,shiftedNormalLikelihood,NNReal.coe_one,mul_one,sub_zero]
    rw [mul_pow,inv_pow,Real.sq_sqrt hv.le,← Real.exp_nat_mul]
    push_cast
    rw [mul_mul_mul_comm,← Real.exp_add]
    have hpre : -(y^2)/2+2*(y^2/2-(y-a)^2/(2*v)) =
        a^2/(2-v) - b*(y-d)^2 := by rw [mul_comm (2 : ℝ)]; exact hphase y
    rw [hpre,sub_eq_add_neg,Real.exp_add]
    unfold c
    ring
  rw [he,integral_const_mul]
  rw [show (fun y : ℝ ↦ Real.exp (-b*(y-d)^2)) =
      (fun y : ℝ ↦ (fun x : ℝ ↦ Real.exp (-b*x^2)) (y + (-d))) from by
        funext y; rw [sub_eq_add_neg]]
  rw [integral_add_right_eq_self (fun x : ℝ ↦ Real.exp (-b*x^2)) (-d),integral_gaussian]
  unfold c b slowSquarePrefactor
  ring

/-- At the actual small mean variance, the square of the exact conditional
second-moment profile is integrable. This is the scalar bound needed when
combining the two slow rows with the full fast likelihood. -/
theorem slowSecondMomentProfile_sq_integrable {m : ℝ} (hm : 0 ≤ m) (hs : m < 1/9) :
    Integrable (fun a ↦ (slowSquarePrefactor (1-m) * Real.exp (a^2/(1+m)))^2)
      (gaussianReal 0 ⟨m,hm⟩) := by
  by_cases h₀ : m = 0
  · subst m
    rw [show (⟨(0 : ℝ),hm⟩ : ℝ≥0) = 0 from rfl,gaussianReal_zero_var]
    exact integrable_dirac (by simp)
  have hm₀ : 0 < m := lt_of_le_of_ne hm (Ne.symm h₀)
  have hv₀ : (⟨m,hm⟩ : ℝ≥0) ≠ 0 := fun h ↦ h₀ (congrArg NNReal.toReal h)
  let B : ℝ := 1/(2*m) - 2/(1+m)
  have hB : 0 < B := by
    have hL : 0 < 2*m := by positivity
    have hR : 0 < 1+m := by linarith
    unfold B
    rw [sub_pos,div_lt_div_iff₀ hR hL]
    linarith
  rw [gaussianReal_of_var_ne_zero _ hv₀]
  apply (integrable_withDensity_iff (measurable_gaussianPDF _ _)
    (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)).2
  have he : (fun a ↦ (slowSquarePrefactor (1-m) * Real.exp (a^2/(1+m)))^2 *
      (gaussianPDF 0 ⟨m,hm⟩ a).toReal) =
      (fun a ↦ ((slowSquarePrefactor (1-m))^2 * (Real.sqrt (2*Real.pi*m))⁻¹) *
        Real.exp (-B*a^2)) := by
    funext a
    rw [show (gaussianPDF 0 ⟨m,hm⟩ a).toReal = gaussianPDFReal 0 ⟨m,hm⟩ a from
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 ⟨m,hm⟩ a)]
    simp only [gaussianPDFReal,NNReal.coe_mk,sub_zero,mul_pow,← Real.exp_nat_mul]
    push_cast
    let C := (Real.sqrt (2*Real.pi*m))⁻¹
    let J := slowSquarePrefactor (1-m)
    have he : (-(a^2)/(2*m)) + 2*(a^2/(1+m)) = -B*a^2 := by
      unfold B
      ring
    calc
      _ = (J^2*C) *(Real.exp (-(a^2)/(2*m)) * Real.exp (2*(a^2/(1+m)))) := by
        unfold J C
        ring
      _ = _ := by rw [← Real.exp_add,he]
  rw [he]
  exact (integrable_exp_neg_mul_sq hB).const_mul _

/-- At the actual small mean variance, the fourth power of the exact conditional
second-moment profile is integrable. This is the scalar bound needed when
combining the two slow rows with the full fast likelihood. -/
theorem slowSecondMomentProfile_fourth_integrable {m : ℝ} (hm : 0 ≤ m) (hs : m < 1/9) :
    Integrable (fun a ↦ (slowSquarePrefactor (1-m) * Real.exp (a^2/(1+m)))^4)
      (gaussianReal 0 ⟨m,hm⟩) := by
  by_cases h₀ : m = 0
  · subst m
    rw [show (⟨(0 : ℝ),hm⟩ : ℝ≥0) = 0 from rfl,gaussianReal_zero_var]
    exact integrable_dirac (by simp)
  have hm₀ : 0 < m := lt_of_le_of_ne hm (Ne.symm h₀)
  have hv₀ : (⟨m,hm⟩ : ℝ≥0) ≠ 0 := fun h ↦ h₀ (congrArg NNReal.toReal h)
  let B : ℝ := 1/(2*m) - 4/(1+m)
  have hB : 0 < B := by
    have hL : 0 < 2*m := by positivity
    have hR : 0 < 1+m := by linarith
    unfold B
    rw [sub_pos,div_lt_div_iff₀ hR hL]
    linarith
  rw [gaussianReal_of_var_ne_zero _ hv₀]
  apply (integrable_withDensity_iff (measurable_gaussianPDF _ _)
    (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)).2
  have he : (fun a ↦ (slowSquarePrefactor (1-m) * Real.exp (a^2/(1+m)))^4 *
      (gaussianPDF 0 ⟨m,hm⟩ a).toReal) =
      (fun a ↦ ((slowSquarePrefactor (1-m))^4 * (Real.sqrt (2*Real.pi*m))⁻¹) *
        Real.exp (-B*a^2)) := by
    funext a
    rw [show (gaussianPDF 0 ⟨m,hm⟩ a).toReal = gaussianPDFReal 0 ⟨m,hm⟩ a from
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 ⟨m,hm⟩ a)]
    simp only [gaussianPDFReal,NNReal.coe_mk,sub_zero,mul_pow,← Real.exp_nat_mul]
    push_cast
    let C := (Real.sqrt (2*Real.pi*m))⁻¹
    let J := slowSquarePrefactor (1-m)
    have he : (-(a^2)/(2*m)) + 4*(a^2/(1+m)) = -B*a^2 := by
      unfold B
      ring
    calc
      _ = (J^4*C) *(Real.exp (-(a^2)/(2*m)) * Real.exp (4*(a^2/(1+m)))) := by
        unfold J C
        ring
      _ = _ := by rw [← Real.exp_add,he]
  rw [he]
  exact (integrable_exp_neg_mul_sq hB).const_mul _

theorem map_normalAffine_eq_likelihood (a : ℝ) {v : ℝ} (hv : 0 < v) :
    (gaussianReal 0 1).map (fun y ↦ a+Real.sqrt v*y) =
      (gaussianReal 0 1).withDensity (fun y ↦ ENNReal.ofReal (shiftedNormalLikelihood a v y)) := by
  rw [shiftedNormalLikelihood_withDensity a hv]
  have hC : (⟨(Real.sqrt v)^2,sq_nonneg _⟩ : ℝ≥0) = ⟨v,hv.le⟩ :=
    Subtype.ext (Real.sq_sqrt hv.le)
  have ha : Measurable (fun x : ℝ ↦ a+x) := measurable_id.const_add _
  have hm : Measurable (fun x : ℝ ↦ Real.sqrt v*x) := measurable_id.const_mul _
  change (gaussianReal 0 1).map ((fun x : ℝ ↦ a+x) ∘ (fun x : ℝ ↦ Real.sqrt v*x)) = _
  rw [← Measure.map_map ha hm,gaussianReal_map_const_mul,gaussianReal_map_const_add,
    mul_zero,zero_add,mul_one,hC]

theorem shiftedNormalLikelihood_sq_integrable (a : ℝ) {v : ℝ} (hv : 0 < v) (h₂ : v < 2) :
    Integrable (fun y ↦ (shiftedNormalLikelihood a v y)^2) (gaussianReal 0 1) := by
  by_contra h
  have he := integral_shiftedNormalLikelihood_sq a hv h₂
  rw [integral_undef h] at he
  exact (mul_pos (slowSquarePrefactor_pos hv h₂) (Real.exp_pos _)).ne' he.symm

def slowPairLikelihood (a b v w : ℝ) (z : ℝ × ℝ) : ℝ :=
  shiftedNormalLikelihood a v z.1 * shiftedNormalLikelihood b w z.2

theorem measurable_slowPairLikelihood {Z : Type*} [MeasurableSpace Z] {a b : Z → ℝ}
    (ha : Measurable a) (hb : Measurable b) (v w : ℝ) :
    Measurable (fun z : Z × (ℝ × ℝ) ↦ slowPairLikelihood (a z.1) (b z.1) v w z.2) := by
  let projectOld : Z × (ℝ × ℝ) → Z := Prod.fst
  let projectTrue (x : Z × (ℝ × ℝ)) : ℝ := x.2.1
  let projectFalse (x : Z × (ℝ × ℝ)) : ℝ := x.2.2
  have ho : Measurable projectOld := measurable_fst
  have ht : Measurable projectTrue := measurable_fst.comp measurable_snd
  have hf : Measurable projectFalse := measurable_snd.comp measurable_snd
  have h1 := measurable_shiftedNormalLikelihood_apply (ha.comp ho) ht v
  have h2 := measurable_shiftedNormalLikelihood_apply (hb.comp ho) hf w
  exact h1.mul h2

theorem slowPairAffine_density (a b : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    let γ := gaussianReal 0 1
    (γ.prod γ).map (fun (x,y) ↦ (a+Real.sqrt v*x,b+Real.sqrt w*y)) =
      (γ.prod γ).withDensity (fun z ↦ ENNReal.ofReal (slowPairLikelihood a b v w z)) := by
  let γ := gaussianReal 0 1
  let q (x : ℝ) := ENNReal.ofReal (shiftedNormalLikelihood a v x)
  let p (y : ℝ) := ENNReal.ofReal (shiftedNormalLikelihood b w y)
  have hq : Measurable q := (measurable_shiftedNormalLikelihood_const a v).ennreal_ofReal
  have hp : Measurable p := (measurable_shiftedNormalLikelihood_const b w).ennreal_ofReal
  have ha : Measurable (fun x : ℝ ↦ a+Real.sqrt v*x) :=
    (measurable_id.const_mul _).const_add _
  have hb : Measurable (fun y : ℝ ↦ b+Real.sqrt w*y) :=
    (measurable_id.const_mul _).const_add _
  change (γ.prod γ).map (Prod.map (fun x ↦ a+Real.sqrt v*x) (fun y ↦ b+Real.sqrt w*y)) =
    (γ.prod γ).withDensity (fun z ↦ ENNReal.ofReal (slowPairLikelihood a b v w z))
  rw [← Measure.map_prod_map _ _ ha hb,map_normalAffine_eq_likelihood a hv,
    map_normalAffine_eq_likelihood b hw]
  change (γ.withDensity q).prod (γ.withDensity p) = _
  rw [prod_withDensity_right hp,prod_withDensity_left hq]
  have hQ : Measurable (fun z : ℝ × ℝ ↦ q z.1) := hq.comp measurable_fst
  have hP : Measurable (fun z : ℝ × ℝ ↦ p z.2) := hp.comp measurable_snd
  rw [← withDensity_mul (γ.prod γ) hQ hP]
  have he : (fun z : ℝ × ℝ ↦ q z.1*p z.2) =
      (fun z ↦ ENNReal.ofReal (slowPairLikelihood a b v w z)) := by
    funext z
    exact (ENNReal.ofReal_mul (shiftedNormalLikelihood_pos a hv z.1).le).symm
  change (γ.prod γ).withDensity (fun z ↦ q z.1*p z.2) = _
  rw [he]

theorem slowPairLikelihood_sq_integrable (a b : ℝ) {v w : ℝ}
    (hv : 0 < v) (hv₂ : v < 2) (hw : 0 < w) (hw₂ : w < 2) :
    Integrable (fun z ↦ (slowPairLikelihood a b v w z)^2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  simpa only [slowPairLikelihood,mul_pow] using
    (shiftedNormalLikelihood_sq_integrable a hv hv₂).mul_prod
      (shiftedNormalLikelihood_sq_integrable b hw hw₂)

theorem integral_slowPairLikelihood_sq (a b : ℝ) {v w : ℝ}
    (hv : 0 < v) (hv₂ : v < 2) (hw : 0 < w) (hw₂ : w < 2) :
    (∫ z, (slowPairLikelihood a b v w z)^2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (slowSquarePrefactor v * Real.exp (a^2/(2-v))) *
        (slowSquarePrefactor w * Real.exp (b^2/(2-w))) := by
  simp only [slowPairLikelihood,mul_pow]
  rw [integral_prod_mul (fun x ↦ (shiftedNormalLikelihood a v x)^2)
    (fun y ↦ (shiftedNormalLikelihood b w y)^2),
    integral_shiftedNormalLikelihood_sq a hv hv₂,integral_shiftedNormalLikelihood_sq b hw hw₂]

#print axioms shiftedNormalLikelihood_withDensity
#print axioms slowPairAffine_density
#print axioms integral_slowPairLikelihood_sq
#print axioms integral_shiftedNormalLikelihood_sq
#print axioms slowSecondMomentProfile_sq_integrable
#print axioms slowSecondMomentProfile_fourth_integrable

end PositiveHurstFBM
