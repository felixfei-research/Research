import SpinCone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

noncomputable section
namespace BaranSpin
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev State (E : Type*) := (ℝ × E) × ℝ

def trace (s : State E) : ℝ := s.1.1 + s.2

def productCone (s : State E) : Prop := lorentzCone s.1 ∧ 0 ≤ s.2

def coneBody (s : State E) : Prop := productCone s ∧ trace s = 1

def productMul (a s : State E) : State E := (spinMul a.1 s.1,a.2*s.2)

def productQuadratic (a s : State E) : State E := (spinQuadratic a.1 s.1,a.2^2*s.2)

def inscribedEllipse (s v : State E) : Prop :=
  ∃ b : State E, trace b = 0 ∧
    ∀ t : ℝ, coneBody (s + Real.sin t • v + (1-Real.cos t) • b)

def energy (s a : State E) : ℝ := trace (productQuadratic a s)

theorem trace_add (a b : State E) : trace (a+b) = trace a+trace b := by
  unfold trace; simp only [Prod.fst_add, Prod.snd_add]; ring

theorem trace_smul (a : State E) (t : ℝ) : trace (t • a) = t * trace a := by
  unfold trace; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem trace_sub (a b : State E) : trace (a-b) = trace a-trace b := by
  unfold trace; simp only [Prod.fst_sub, Prod.snd_sub]; ring

theorem productCone_add {a b : State E} (ha : productCone a) (hb : productCone b) :
    productCone (a+b) := ⟨lorentzCone_add ha.1 hb.1,add_nonneg ha.2 hb.2⟩

theorem productCone_smul {a : State E} {t : ℝ} (ht : 0 ≤ t) (ha : productCone a) :
    productCone (t • a) := ⟨lorentzCone_smul ht ha.1,mul_nonneg ht ha.2⟩

theorem productQuadratic_cone (a s : State E) (hs : productCone s) :
    productCone (productQuadratic a s) :=
  ⟨spinQuadratic_cone a.1 s.1 hs.1,mul_nonneg (sq_nonneg _) hs.2⟩

theorem productQuadratic_binomial (a s : State E) (c d : ℝ) :
    productQuadratic ((c+d*a.1.1,d • a.1.2),c+d*a.2) s =
      c^2 • s + (2*c*d) • productMul a s + d^2 • productQuadratic a s := by
  apply Prod.ext
  · exact spinQuadratic_binomial a.1 s.1 c d
  · simp only [productQuadratic,productMul,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    ring

theorem ellipse_of_energy_le_one (s a : State E) (hs : coneBody s)
    (ht : trace (productMul a s) = 0) (hE : energy s a ≤ 1) :
    inscribedEllipse s (productMul a s) := by
  let b := (1/2:ℝ) • (productQuadratic a s - energy s a • s)
  have hb : trace b = 0 := by
    simp only [b,trace_smul,trace_sub,hs.2]
    unfold energy
    ring
  refine ⟨b,hb,fun t => ⟨?_,?_⟩⟩
  · let c := Real.cos (t/2)
    let d := Real.sin (t/2)
    have hsin : Real.sin t = 2*c*d := by
      rw [show t = 2*(t/2) by ring,Real.sin_two_mul]
      dsimp [c,d]; ring
    have hcos : 1-Real.cos t = 2*d^2 := by
      rw [show t = 2*(t/2) by ring,Real.cos_two_mul]
      dsimp [d]
      nlinarith [Real.sin_sq_add_cos_sq (t/2)]
    have hsum : c^2+d^2=1 := by
      simpa [c,d,add_comm] using Real.sin_sq_add_cos_sq (t/2)
    have hm : c^2 + d^2*(1-energy s a) = 1-(2*d^2)*(1/2:ℝ)*energy s a := by
      linear_combination hsum
    have hcurve := productCone_add
      (productQuadratic_cone ((c+d*a.1.1,d • a.1.2),c+d*a.2) s hs.1)
      (productCone_smul (mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hE)) hs.1)
    rw [productQuadratic_binomial] at hcurve
    convert hcurve using 1
    rw [hsin,hcos]
    dsimp [b]
    conv_lhs =>
      congr
      congr
      rw [← one_smul ℝ s,← hsum]
    module

  · rw [trace_add,trace_add,trace_smul,trace_smul,hs.2,ht,hb,mul_zero,mul_zero,add_zero,add_zero]

#print axioms ellipse_of_energy_le_one
end BaranSpin
end

noncomputable section
namespace BaranSpin
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def interiorConeBody (s : State E) : Prop :=
  ‖s.1.2‖ < s.1.1 ∧ 0 < s.2 ∧ trace s = 1

def axis (a : E) : E := ‖a‖⁻¹ • a

theorem axis_scaled (a : E) : ‖a‖ • axis a = a := by
  by_cases h : a = 0
  · simp [h]
  · unfold axis
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

theorem axis_inner (a : E) : ⟪axis a,a⟫ = ‖a‖ := by
  by_cases h : a = 0
  · simp [h]
  · unfold axis
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h),one_mul]

theorem axis_norm (a : E) : ‖axis a‖ ≤ 1 := by
  by_cases h : a = 0
  · simp [axis,h]
  · unfold axis
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

def effectPlus (a : E) (s : State E) : ℝ := (s.1.1 + ⟪axis a,s.1.2⟫)/2
def effectMinus (a : E) (s : State E) : ℝ := (s.1.1 - ⟪axis a,s.1.2⟫)/2

theorem axis_bound (a z : E) : |⟪axis a,z⟫| ≤ ‖z‖ :=
  (abs_real_inner_le_norm _ _).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (axis_norm a) (norm_nonneg z))

theorem effects_nonneg (a : E) (s : State E) (hs : productCone s) :
    0 ≤ effectPlus a s ∧ 0 ≤ effectMinus a s := by
  have H := abs_le.mp ((axis_bound a s.1.2).trans hs.1)
  unfold effectPlus effectMinus
  constructor <;> linarith

theorem effects_pos (a : E) (s : State E) (hs : interiorConeBody s) :
    0 < effectPlus a s ∧ 0 < effectMinus a s := by
  have H := abs_lt.mp (lt_of_le_of_lt (axis_bound a s.1.2) hs.1)
  unfold effectPlus effectMinus
  constructor <;> linarith

theorem effectPlus_mul (a s : State E) :
    effectPlus a.1.2 (productMul a s) = (a.1.1+‖a.1.2‖) * effectPlus a.1.2 s := by
  unfold effectPlus productMul spinMul
  simp only [inner_add_right,real_inner_smul_right,axis_inner]
  have H : ⟪a.1.2,s.1.2⟫ = ‖a.1.2‖ * ⟪axis a.1.2,s.1.2⟫ := by
    rw [← real_inner_smul_left,axis_scaled]
  rw [H]
  ring

theorem effectMinus_mul (a s : State E) :
    effectMinus a.1.2 (productMul a s) = (a.1.1-‖a.1.2‖) * effectMinus a.1.2 s := by
  unfold effectMinus productMul spinMul
  simp only [inner_add_right,real_inner_smul_right,axis_inner]
  have H : ⟪a.1.2,s.1.2⟫ = ‖a.1.2‖ * ⟪axis a.1.2,s.1.2⟫ := by
    rw [← real_inner_smul_left,axis_scaled]
  rw [H]
  ring

theorem energy_effects (s a : State E) :
    energy s a = (a.1.1+‖a.1.2‖)^2 * effectPlus a.1.2 s +
      (a.1.1-‖a.1.2‖)^2 * effectMinus a.1.2 s + a.2^2*s.2 := by
  unfold energy trace productQuadratic spinQuadratic effectPlus effectMinus
  dsimp only
  have H : ⟪a.1.2,s.1.2⟫ = ‖a.1.2‖ * ⟪axis a.1.2,s.1.2⟫ := by
    rw [← real_inner_smul_left,axis_scaled]
  rw [H]
  ring

end BaranSpin
end

noncomputable section
namespace BaranSpin
open scoped RealInnerProductSpace

theorem nonnegative_sinusoid_squared (p v b : ℝ) (hp : 0 < p)
    (H : ∀ t : ℝ, 0 ≤ p + Real.sin t*v + (1-Real.cos t)*b) :
    v^2 ≤ p*(p+2*b) := by
  have hA : 0 ≤ p+2*b := by simpa only [Real.sin_pi,Real.cos_pi,zero_mul,add_zero,sub_neg_eq_add,one_add_one_eq_two] using H Real.pi
  by_cases hv : v = 0
  · simp [hv,mul_nonneg hp.le hA]
  let x := -p/v
  have hs := H (2*Real.arctan x)
  have hsqrt : (Real.sqrt (1+x^2))^2 = 1+x^2 := Real.sq_sqrt (by positivity)
  have hsin : Real.sin (2*Real.arctan x) = 2*x/(1+x^2) := by
    rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
    rw [show 2 * (x / √(1+x^2)) * (1 / √(1+x^2)) = 2*x / (√(1+x^2))^2 by ring]
    rw [hsqrt]
  have hcos : 1-Real.cos (2*Real.arctan x) = 2*x^2/(1+x^2) := by
    rw [Real.cos_two_mul,Real.cos_arctan,div_pow,one_pow,hsqrt]
    have hn : 1+x^2 ≠ 0 := by positivity
    field_simp
    <;> ring
  rw [hsin,hcos] at hs
  have hpoly : 0 ≤ p+2*v*x+(p+2*b)*x^2 := by
    have Z := mul_nonneg hs (show 0 ≤ 1+x^2 by positivity)
    convert Z using 1
    have hn : 1+x^2 ≠ 0 := by positivity
    field_simp
    <;> ring
  have hx : v*x = -p := by dsimp [x]; field_simp
  have hx2 : v^2*x^2 = p^2 := by rw [← mul_pow,hx]; ring
  have hh := mul_nonneg hpoly (sq_nonneg v)
  have h : 0 ≤ p*(p*(p+2*b)-v^2) := by
    calc
      _ ≤ (p+2*v*x+(p+2*b)*x^2)*v^2 := hh
      _ = (p+2*(v*x))*v^2+(p+2*b)*(v^2*x^2) := by ring
      _ = _ := by rw [hx,hx2]; ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem energy_le_one_of_ellipse (s a : State E) (hs : interiorConeBody s)
    (h : inscribedEllipse s (productMul a s)) : energy s a ≤ 1 := by
  obtain ⟨b, hb, hB⟩ := h
  let m := a.1.2
  let v := productMul a s
  have hproj (t : ℝ) := effects_nonneg m _ (hB t).1
  have HPlus := nonnegative_sinusoid_squared (effectPlus m s) (effectPlus m v) (effectPlus m b)
    (effects_pos m s hs).1 (by
      intro t
      have Q := (hproj t).1
      unfold effectPlus at Q ⊢
      simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        inner_add_right,real_inner_smul_right] at Q
      linarith)
  have HMinus := nonnegative_sinusoid_squared (effectMinus m s) (effectMinus m v) (effectMinus m b)
    (effects_pos m s hs).2 (by
      intro t
      have Q := (hproj t).2
      unfold effectMinus at Q ⊢
      simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        inner_add_right,real_inner_smul_right] at Q
      linarith)
  have H₀ := nonnegative_sinusoid_squared s.2 v.2 b.2 hs.2.1 (by
    intro t
    exact (hB t).1.2)
  dsimp only [m,v] at HPlus HMinus H₀
  rw [effectPlus_mul] at HPlus
  rw [effectMinus_mul] at HMinus
  change (a.2*s.2)^2 ≤ _ at H₀
  have PPlus := (effects_pos a.1.2 s hs).1
  have PMinus := (effects_pos a.1.2 s hs).2
  have SPlus : (a.1.1+‖a.1.2‖)^2*effectPlus a.1.2 s ≤
      effectPlus a.1.2 s+2*effectPlus a.1.2 b := by
    apply (mul_le_mul_iff_of_pos_left PPlus).mp
    convert HPlus using 1 <;> ring
  have SMinus : (a.1.1-‖a.1.2‖)^2*effectMinus a.1.2 s ≤
      effectMinus a.1.2 s+2*effectMinus a.1.2 b := by
    apply (mul_le_mul_iff_of_pos_left PMinus).mp
    convert HMinus using 1 <;> ring
  have S₀ : a.2^2*s.2 ≤ s.2+2*b.2 := by
    apply (mul_le_mul_iff_of_pos_left hs.2.1).mp
    convert H₀ using 1 <;> ring
  rw [energy_effects]
  have hS := hs.2.2
  unfold trace at hb hS
  unfold effectPlus at SPlus
  unfold effectMinus at SMinus
  unfold effectPlus effectMinus
  linarith

theorem spin_cone_exact_ellipse_criterion (s a : State E) (hs : interiorConeBody s)
    (ht : trace (productMul a s) = 0) :
    inscribedEllipse s (productMul a s) ↔ energy s a ≤ 1 := by
  refine ⟨energy_le_one_of_ellipse s a hs, ?_⟩
  exact ellipse_of_energy_le_one s a ⟨⟨hs.1.le,hs.2.1.le⟩,hs.2.2⟩ ht
#print axioms spin_cone_exact_ellipse_criterion
end BaranSpin
end

noncomputable section
namespace BaranSpin
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def spinScalarInv (s v : State E) : ℝ :=
  (s.1.1*v.1.1 - ⟪s.1.2,v.1.2⟫)/(s.1.1^2-‖s.1.2‖^2)

def spinMetricInv (s v : State E) : State E :=
  ((spinScalarInv s v,s.1.1⁻¹ • (v.1.2-spinScalarInv s v • s.1.2)),v.2/s.2)

theorem productMul_spinMetricInv (s v : State E) (hs : interiorConeBody s) :
    productMul (spinMetricInv s v) s = v := by
  have hp : 0 < s.1.1 := (norm_nonneg _).trans_lt hs.1
  have hD : 0 < s.1.1^2-‖s.1.2‖^2 := by nlinarith [hs.1, norm_nonneg s.1.2]
  have hA : spinScalarInv s v * (s.1.1^2-‖s.1.2‖^2) =
      s.1.1*v.1.1 - ⟪s.1.2,v.1.2⟫ := by
    exact div_mul_cancel₀ _ hD.ne'
  apply Prod.ext
  · apply Prod.ext
    · simp only [productMul,spinMetricInv,spinMul,real_inner_smul_left,inner_sub_left,
        real_inner_self_eq_norm_sq]
      rw [real_inner_comm s.1.2 v.1.2]
      apply (mul_left_cancel₀ hp.ne')
      have HC (x : ℝ) : s.1.1 * (s.1.1⁻¹ * x) = x := by rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
      rw [mul_add,HC]
      linear_combination hA
    · simp only [productMul,spinMetricInv,spinMul]
      rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul,add_sub_cancel]
  · exact div_mul_cancel₀ _ hs.2.1.ne'

/-- Exact form on every affine tangent of the explicit solid cone, in the
inscribed-ellipse unit-ball definition of the metric. -/
theorem cone_tangent_exact_ellipse (s v : State E) (hs : interiorConeBody s)
    (hv : trace v = 0) :
    inscribedEllipse s v ↔ energy s (spinMetricInv s v) ≤ 1 := by
  have H := productMul_spinMetricInv s v hs
  have Q := spin_cone_exact_ellipse_criterion s (spinMetricInv s v) hs (show trace (productMul (spinMetricInv s v) s) = 0 by simpa only [H] using hv)
  rwa [H] at Q

#print axioms cone_tangent_exact_ellipse
end BaranSpin
end

noncomputable section
namespace BaranSpin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def chartState (p : ℝ) (z : E) : State E := ((p,z),1-p)
def chartTangent (q : ℝ) (w : E) : State E := ((q,w),-q)

def explicitConeEllipse (p : ℝ) (z : E) (q : ℝ) (w : E) : Prop :=
  ∃ b : ℝ, ∃ c : E, ∀ t : ℝ,
    ‖z + Real.sin t • w + (1-Real.cos t) • c‖ ≤ p+Real.sin t*q+(1-Real.cos t)*b ∧
      p+Real.sin t*q+(1-Real.cos t)*b ≤ 1

theorem explicitConeEllipse_iff (p : ℝ) (z : E) (q : ℝ) (w : E) :
    explicitConeEllipse p z q w ↔ inscribedEllipse (chartState p z) (chartTangent q w) := by
  constructor
  · rintro ⟨b,c,h⟩
    refine ⟨chartTangent b c, by simp [trace,chartTangent], fun t => ⟨⟨?_,?_⟩,?_⟩⟩
    · exact (h t).1
    · have H := (h t).2
      change 0 ≤ 1-p + Real.sin t*(-q) +(1-Real.cos t)*(-b)
      linarith
    · rw [trace_add,trace_add,trace_smul,trace_smul]
      simp [trace,chartState,chartTangent]
  · rintro ⟨b,hb,h⟩
    refine ⟨b.1.1,b.1.2,fun t => ⟨(h t).1.1,?_⟩⟩
    have H := (h t).1.2
    change 0 ≤ 1-p + Real.sin t*(-q) + (1-Real.cos t)*b.2 at H
    have B : b.2 = -b.1.1 := by unfold trace at hb; linarith
    rw [B] at H
    linarith

/-- For the actual solid cone of §5, this is both directions of the ellipse
formula at any interior point and for every affine tangent. -/
theorem actual_solid_cone_exact_ellipse_metric (p : ℝ) (z : E) (q : ℝ) (w : E)
    (hp : ‖z‖ < p) (h1 : p < 1) :
    explicitConeEllipse p z q w ↔
      energy (chartState p z) (spinMetricInv (chartState p z) (chartTangent q w)) ≤ 1 := by
  rw [explicitConeEllipse_iff]
  apply cone_tangent_exact_ellipse
  · exact ⟨hp,sub_pos.mpr h1,by simp [trace,chartState]⟩
  · simp [trace,chartTangent]
#print axioms actual_solid_cone_exact_ellipse_metric
end BaranSpin
end

noncomputable section
namespace BaranSpin
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def tracePairing (a v : State E) : ℝ := a.1.1*v.1.1 + ⟪a.1.2,v.1.2⟫ + a.2*v.2

theorem energy_eq_tracePairing (s a : State E) :
    energy s a = tracePairing a (productMul a s) := by
  simp only [energy,trace,productQuadratic,spinQuadratic,tracePairing,productMul,spinMul,
    inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

def coneMetricFormula (p : ℝ) (z : E) (q : ℝ) (w : E) : ℝ :=
  ‖w‖^2/p + (p*q - ⟪z,w⟫)^2/(p*(p^2-‖z‖^2)) + q^2/(1-p)

theorem coneMetricFormula_eq (p : ℝ) (z : E) (q : ℝ) (w : E)
    (hp : ‖z‖ < p) (h1 : p < 1) :
    energy (chartState p z) (spinMetricInv (chartState p z) (chartTangent q w)) =
      coneMetricFormula p z q w := by
  have hs : interiorConeBody (chartState p z) :=
    ⟨hp,sub_pos.mpr h1,by simp [trace,chartState]⟩
  rw [energy_eq_tracePairing,productMul_spinMetricInv _ _ hs]
  simp only [tracePairing,spinMetricInv,spinScalarInv,chartState,chartTangent,coneMetricFormula,
    real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq]
  have hpp : p ≠ 0 := ((norm_nonneg _).trans_lt hp).ne'
  have hD : p^2-‖z‖^2 ≠ 0 := ne_of_gt (by nlinarith [norm_nonneg z])
  have hq : 1-p ≠ 0 := (sub_pos.mpr h1).ne'
  field_simp
  <;> ring

theorem explicitSolidConeEllipse_iff_formula (p : ℝ) (z : E) (q : ℝ) (w : E)
    (hp : ‖z‖ < p) (h1 : p < 1) :
    explicitConeEllipse p z q w ↔ coneMetricFormula p z q w ≤ 1 := by
  rw [actual_solid_cone_exact_ellipse_metric _ _ _ _ hp h1,coneMetricFormula_eq _ _ _ _ hp h1]

#print axioms explicitSolidConeEllipse_iff_formula
end BaranSpin
end
