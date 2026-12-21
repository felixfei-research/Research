import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual d=2 quartic calculation in the two-complex-dimensional null plane.
Every complex null polarization and every complex correction coefficient in
the seven degree-six angular modes are included. The analytic normal-space,
Taylor and modulation arguments of the original manuscript are not asserted.
-/
noncomputable section
namespace StrichartzQuarticD2
open Set MeasureTheory AddCircle
open scoped ComplexConjugate BigOperators InnerProductSpace ENNReal

abbrev RP := List (ℕ × ℚ)

def mulPoly (p q : RP) : RP :=
  p.flatMap fun A => q.map fun B => (A.1+B.1,A.2*B.2)

/-- L₁¹(X) and its square; T is X times that square. -/
def W : RP := [(0,2),(1,-1)]
def S : RP := mulPoly W W
def T : RP := S.map (fun t => (t.1+1,t.2))

/-- The radial Laguerre factors for frequencies 0, ±2, ±4, ±6. -/
def H0 : RP := [(0,1),(1,-3),(2,3/2),(3,-1/6)]
def H2 : RP := [(0,6),(1,-4),(2,1/2)]
def H4 : RP := [(0,5),(1,-1)]
def H6 : RP := [(0,1)]

def mQ (l : ℚ) (k : ℕ) (p : RP) : ℚ :=
  (p.map fun t => t.2 * ((k+t.1).factorial : ℚ) * l^(k+t.1)).sum

def m (l : ℚ) (k : ℕ) (p : RP) : ℝ := (mQ l k p : ℝ)

private lemma sS : m (1/3) 1 S = (2/3:ℝ) := by
  have h : mQ (1/3) 1 S = (2/3:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

private lemma fS : m 1 1 S = (2:ℝ) := by
  have h : mQ 1 1 S = (2:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

private lemma sH0 : m (1/3) 0 H0 = (8/27:ℝ) := by
  have h : mQ (1/3) 0 H0 = (8/27:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

private lemma sT : m (1/3) 0 T = (2/3:ℝ) := by
  have h : mQ (1/3) 0 T = (2/3:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

private lemma s00 : m (1/3) 0 (mulPoly H0 H0) = (245/729:ℝ) := by
  have h : mQ (1/3) 0 (mulPoly H0 H0) = (245/729:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

private lemma s0T : m (1/3) 0 (mulPoly H0 T) = (10/243:ℝ) := by
  have h : mQ (1/3) 0 (mulPoly H0 T) = (10/243:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

private lemma sTT : m (1/3) 0 (mulPoly T T) = (16/27:ℝ) := by
  have h : mQ (1/3) 0 (mulPoly T T) = (16/27:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

private lemma s22 : m (1/3) 2 (mulPoly H2 H2) = (172/81:ℝ) := by
  have h : mQ (1/3) 2 (mulPoly H2 H2) = (172/81:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

private lemma s2S : m (1/3) 2 (mulPoly H2 S) = (88/81:ℝ) := by
  have h : mQ (1/3) 2 (mulPoly H2 S) = (88/81:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

private lemma sSS : m (1/3) 2 (mulPoly S S) = (16/27:ℝ) := by
  have h : mQ (1/3) 2 (mulPoly S S) = (16/27:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

private lemma s44 : m (1/3) 4 (mulPoly H4 H4) = (280/81:ℝ) := by
  have h : mQ (1/3) 4 (mulPoly H4 H4) = (280/81:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

private lemma s66 : m (1/3) 6 (mulPoly H6 H6) = (80/81:ℝ) := by
  have h : mQ (1/3) 6 (mulPoly H6 H6) = (80/81:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

private lemma f00 : m 1 0 (mulPoly H0 H0) = (1:ℝ) := by
  have h : mQ 1 0 (mulPoly H0 H0) = (1:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

private lemma f22 : m 1 2 (mulPoly H2 H2) = (12:ℝ) := by
  have h : mQ 1 2 (mulPoly H2 H2) = (12:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

private lemma f44 : m 1 4 (mulPoly H4 H4) = (120:ℝ) := by
  have h : mQ 1 4 (mulPoly H4 H4) = (120:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

private lemma f66 : m 1 6 (mulPoly H6 H6) = (720:ℝ) := by
  have h : mQ 1 6 (mulPoly H6 H6) = (720:ℚ) := by decide +kernel
  unfold m
  rw [h] <;> norm_num

def radialDenominator (l : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0, Real.exp (-(l⁻¹*x))

private theorem rawRadial (l : ℝ) (hl : 0<l) (n : ℕ) :
    (∫ x : ℝ in Ioi 0, x^n * Real.exp (-(l⁻¹*x))) =
      l^((n:ℝ)+1)*(n.factorial:ℝ) := by
  calc
    _ = ∫ x : ℝ in Ioi 0, x^(((n:ℝ)+1)-1)*Real.exp (-(l⁻¹*x)) := by
      simp only [add_sub_cancel_right, Real.rpow_natCast]
    _ = _ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi
        (a := (n:ℝ)+1) (by positivity) (inv_pos.mpr hl), Real.Gamma_nat_eq_factorial]
      simp only [one_div, inv_inv]

theorem normalized_radial_monomial (l : ℝ) (hl : 0<l) (n : ℕ) :
    (∫ x : ℝ in Ioi 0, x^n * Real.exp (-(l⁻¹*x))) / radialDenominator l =
      (n.factorial:ℝ)*l^n := by
  have h0 := rawRadial l hl 0
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, Real.rpow_one,
    Nat.factorial_zero, Nat.cast_one, mul_one] at h0
  rw [radialDenominator, rawRadial l hl n, h0, Real.rpow_add hl,
    Real.rpow_natCast, Real.rpow_one]
  apply (div_eq_iff hl.ne').2
  ring

private theorem radialIntegrable (l : ℝ) (hl : 0<l) (n : ℕ) :
    IntegrableOn (fun x : ℝ => x^n * Real.exp (-(l⁻¹*x))) (Ioi 0) := by
  have h₀ : IntegrableOn (fun x : ℝ => Real.exp (-x)*x^n) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      (Real.GammaIntegral_convergent (s := (n:ℝ)+1) (by positivity))
  have h₁ : IntegrableOn (fun x : ℝ => Real.exp (-(l⁻¹*x))*(l⁻¹*x)^n) (Ioi 0) := by
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => Real.exp (-x)*x^n) 0 (inv_pos.mpr hl)).2 (by simpa using h₀)
  have h₂ := h₁.const_mul (l^n)
  refine h₂.congr (Filter.Eventually.of_forall ?_)
  intro x
  change l^n * (Real.exp (-(l⁻¹*x)) * (l⁻¹*x)^n) = x^n * Real.exp (-(l⁻¹*x))
  rw [mul_pow, inv_pow]
  have hn : l^n ≠ 0 := pow_ne_zero _ hl.ne'
  field_simp [hn]
  <;> ring

def radialWeightedPoly (l : ℝ) (k : ℕ) (p : RP) (x : ℝ) : ℝ :=
  (p.map fun t => (t.2:ℝ)*(x^(k+t.1)*Real.exp (-(l⁻¹*x)))).sum

private theorem radialPolyIntegrable (l : ℝ) (hl : 0<l) (k : ℕ) (p : RP) :
    IntegrableOn (radialWeightedPoly l k p) (Ioi 0) := by
  induction p with
  | nil =>
    change Integrable (fun _ : ℝ => (0:ℝ)) (volume.restrict (Ioi (0:ℝ)))
    exact integrable_zero ℝ ℝ _
  | cons t p ih =>
    exact ((radialIntegrable l hl (k+t.1)).const_mul (t.2:ℝ)).add'' ih

/-- The computed moment operator integrates each literal polynomial against
the actual normalized radial Gaussian density in squared-radius coordinates,
including arbitrary radial powers from angular channels. -/
theorem moment_matches_radial_integral (l : ℚ) (hl : 0<l) (k : ℕ) (p : RP) :
    (∫ x : ℝ in Ioi 0, radialWeightedPoly (l:ℝ) k p x) / radialDenominator (l:ℝ) =
      m l k p := by
  have hf : 0 < (l:ℝ) := by exact_mod_cast hl
  induction p with
  | nil => simp [radialWeightedPoly,m,mQ]
  | cons t p ih =>
    change ((∫ x : ℝ in Ioi 0,
      (t.2:ℝ)*(x^(k+t.1)*Real.exp (-((l:ℝ)⁻¹*x))) + radialWeightedPoly (l:ℝ) k p x) /
      radialDenominator (l:ℝ)) = _
    rw [integral_add ((radialIntegrable (l:ℝ) hf (k+t.1)).const_mul (t.2:ℝ))
      (radialPolyIntegrable (l:ℝ) hf k p), integral_const_mul, add_div, mul_div_assoc,
      normalized_radial_monomial _ hf, ih]
    simp only [m,mQ,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
    <;> ring

local instance positivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Actual Haar angular pairing; distinct angular modes are orthogonal,
independently of the radius. The two helical null modes are ±1. -/
theorem angular_gaussian_cross (i j : ℤ) :
    (∫ θ : AddCircle (2*Real.pi), conj (fourier i θ) * fourier j θ ∂haarAddCircle) =
      if i=j then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_fourier (T := 2*Real.pi))) i j
  rw [ContinuousMap.inner_toLp (@haarAddCircle (2*Real.pi) _) (fourier i) (fourier j)] at h
  simpa only [mul_comm] using h

/-- The real part of every polar monomial's crossed expectation is exactly
the diagonal radial moment; no angular rows are taken as numerical inputs. -/
theorem polar_monomial_cross (l : ℝ) (hl : 0<l) (i j : ℤ) (n : ℕ) :
    ((∫ x : ℝ in Ioi 0, (x^n * Real.exp (-(l⁻¹*x))) *
      (∫ θ : AddCircle (2*Real.pi), conj (fourier i θ) * fourier j θ ∂haarAddCircle).re) /
      radialDenominator l) = if i=j then (n.factorial:ℝ)*l^n else 0 := by
  rw [angular_gaussian_cross]
  split_ifs
  · simpa using normalized_radial_monomial l hl n
  · simp

/-- One formula from actual polar integrals to every polynomial row used
in the mode calculation. Products of the written Laguerre factors are
processed by the very same moment operator. -/
theorem polar_polynomial_cross (l : ℚ) (hl : 0<l) (i j : ℤ) (k : ℕ) (p : RP) :
    ((∫ x : ℝ in Ioi 0, radialWeightedPoly (l:ℝ) k p x *
      (∫ θ : AddCircle (2*Real.pi), conj (fourier i θ) * fourier j θ ∂haarAddCircle).re) /
      radialDenominator (l:ℝ)) = if i=j then m l k p else 0 := by
  rw [angular_gaussian_cross]
  split_ifs
  · simpa using moment_matches_radial_integral l hl k p
  · simp

structure Correction where
  q0 : ℂ
  qp2 : ℂ
  qm2 : ℂ
  qp4 : ℂ
  qm4 : ℂ
  qp6 : ℂ
  qm6 : ℂ

def rePair (p q : ℂ) : ℝ := p.re*q.re+p.im*q.im

/-- Radial integration of a single angular channel's |p t + q z|². -/
def blend (l : ℚ) (k : ℕ) (p q : RP) (t z : ℂ) : ℝ :=
  m l k (mulPoly p p)*Complex.normSq t +
    2*m l k (mulPoly p q)*rePair t z + m l k (mulPoly q q)*Complex.normSq z

/-- Literal Eq. (coefficient) after angular integration. Here a=3,
b=1/2, s=3/2, λ=1/3; c₁=0 by odd angular frequency. For
P=(u z+v zbar)W, its square has weights 2uvX, u²z², v²zbar².
The other correction frequencies have no linear forcing. -/
def quartic (u v : ℂ) (Q : Correction) : ℝ :=
  let l : ℚ := 1/3
  let S0 := Complex.normSq u+Complex.normSq v
  let j := m l 1 S
  let pM := m 1 1 S*S0
  let A := 9*j*S0
  let c2 := (3:ℂ)*((m l 0 H0 : ℂ)*Q.q0+(m l 0 T : ℂ)*(2*u*v))
  let E := 9*(blend l 0 H0 T Q.q0 (2*u*v) +
    blend l 2 H2 S Q.qp2 (u^2) + blend l 2 H2 S Q.qm2 (v^2) +
    m l 4 (mulPoly H4 H4)*(Complex.normSq Q.qp4+Complex.normSq Q.qm4) +
    m l 6 (mulPoly H6 H6)*(Complex.normSq Q.qp6+Complex.normSq Q.qm6))
  let qM := m 1 0 (mulPoly H0 H0)*Complex.normSq Q.q0 +
    m 1 2 (mulPoly H2 H2)*(Complex.normSq Q.qp2+Complex.normSq Q.qm2) +
    m 1 4 (mulPoly H4 H4)*(Complex.normSq Q.qp4+Complex.normSq Q.qm4) +
    m 1 6 (mulPoly H6 H6)*(Complex.normSq Q.qp6+Complex.normSq Q.qm6)
  (1/2)*E-(1/8)*(A^2+2*Complex.normSq c2)-(3/2)*qM-(3/8)*pM^2

private lemma norm_linear (a b : ℝ) (u v : ℂ) :
    Complex.normSq ((a:ℂ)*u+(b:ℂ)*v) =
      a^2*Complex.normSq u + b^2*Complex.normSq v + 2*a*b*rePair u v := by
  simp [Complex.normSq_apply,rePair,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring

private lemma norm_sub_scaled (t z : ℂ) (a : ℝ) :
    Complex.normSq (t - (a:ℂ)*z) =
      Complex.normSq t + a^2*Complex.normSq z - 2*a*rePair t z := by
  simp [Complex.normSq_apply,rePair,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  ring

private lemma pair_two (t u v : ℂ) :
    rePair t (2*u*v) = 2*rePair t (u*v) := by
  simp [rePair,Complex.mul_re,Complex.mul_im]
  ring

private lemma norm_three : Complex.normSq (3:ℂ) = (9:ℝ) := by norm_num [Complex.normSq_apply]
private lemma norm_two : Complex.normSq (2:ℂ) = (4:ℝ) := by norm_num [Complex.normSq_apply]

private lemma quartic_coefficients (u v : ℂ) (Q : Correction) :
    quartic u v Q =
      (-10/3)*((Complex.normSq u)^2+(Complex.normSq v)^2) -
      (16/3)*Complex.normSq u*Complex.normSq v -
      (28/27)*rePair Q.q0 (u*v) - (5/27)*Complex.normSq Q.q0 +
      (88/9)*(rePair Q.qp2 (u^2)+rePair Q.qm2 (v^2)) -
      (76/9)*(Complex.normSq Q.qp2+Complex.normSq Q.qm2) -
      (1480/9)*(Complex.normSq Q.qp4+Complex.normSq Q.qm4) -
      (9680/9)*(Complex.normSq Q.qp6+Complex.normSq Q.qm6) := by
  simp only [quartic, blend, sS, fS, sH0, sT, s00, s0T, sTT, s22, s2S,
    sSS, s44, s66, f00, f22, f44, f66, norm_linear, Complex.normSq_mul, norm_three,
    norm_two, map_pow, pair_two]
  ring

/-- Exact optimized coefficient on the entire complex null plane. -/
def optimum (u v : ℂ) : ℝ :=
  -(86/171)*(Complex.normSq u+Complex.normSq v)^2 -
    (7376/2565)*(Complex.normSq u*Complex.normSq v)

private theorem completed_square (u v : ℂ) (Q : Correction) :
    quartic u v Q =
      optimum u v -
      (5/27)*Complex.normSq (Q.q0 - ((-14/5:ℝ):ℂ)*(u*v)) -
      (76/9)*(Complex.normSq (Q.qp2 - ((11/19:ℝ):ℂ)*(u^2)) +
              Complex.normSq (Q.qm2 - ((11/19:ℝ):ℂ)*(v^2))) -
      (1480/9)*(Complex.normSq Q.qp4+Complex.normSq Q.qm4) -
      (9680/9)*(Complex.normSq Q.qp6+Complex.normSq Q.qm6) := by
  rw [quartic_coefficients]
  simp only [optimum,norm_sub_scaled,Complex.normSq_mul,map_pow]
  ring

/-- Every complex null polarization, and every complex coefficient in
the seven exact degree-six correction modes. This proves an attained exact
maximum and uniform strict negativity away from the zero polarization. -/
theorem optimized_dim2_all_polarizations (u v : ℂ) :
    (∀ Q, quartic u v Q ≤ optimum u v) ∧
    (∃ Q, quartic u v Q = optimum u v) ∧
    ((u ≠ 0 ∨ v ≠ 0) → optimum u v < 0) := by
  refine ⟨?_,?_,?_⟩
  · intro Q
    rw [completed_square]
    have h0 := Complex.normSq_nonneg (Q.q0 - ((-14/5:ℝ):ℂ)*(u*v))
    have hp := Complex.normSq_nonneg (Q.qp2 - ((11/19:ℝ):ℂ)*(u^2))
    have hm := Complex.normSq_nonneg (Q.qm2 - ((11/19:ℝ):ℂ)*(v^2))
    have h4p := Complex.normSq_nonneg Q.qp4
    have h4m := Complex.normSq_nonneg Q.qm4
    have h6p := Complex.normSq_nonneg Q.qp6
    have h6m := Complex.normSq_nonneg Q.qm6
    linarith only [h0,hp,hm,h4p,h4m,h6p,h6m]
  · refine ⟨⟨((-14/5:ℝ):ℂ)*(u*v),((11/19:ℝ):ℂ)*(u^2),((11/19:ℝ):ℂ)*(v^2),
      0,0,0,0⟩, ?_⟩
    rw [completed_square]
    simp
  · intro H
    have hS : 0 < Complex.normSq u+Complex.normSq v := by
      rcases H with h | h
      · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg v)
      · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg u) (Complex.normSq_pos.mpr h)
    have hc := mul_pos (by norm_num : (0:ℝ)<86/171) (pow_pos hS 2)
    have hd := mul_nonneg (by norm_num : (0:ℝ) ≤ 7376/2565)
      (mul_nonneg (Complex.normSq_nonneg u) (Complex.normSq_nonneg v))
    unfold optimum
    linarith only [hc,hd]

/-- The manuscript's two normalization endpoints, as consequences of
the all-polarization optimum rather than inputs to the argument. -/
theorem exact_dim2_endpoints :
    optimum (1:ℂ) 0 = (-86/171:ℝ) ∧
    optimum (1/2:ℂ) (1/2:ℂ) = (-1567/5130:ℝ) := by
  norm_num [optimum,Complex.normSq_apply,Complex.div_re,Complex.div_im]

#print axioms StrichartzQuarticD2.moment_matches_radial_integral
#print axioms StrichartzQuarticD2.polar_polynomial_cross
#print axioms StrichartzQuarticD2.optimized_dim2_all_polarizations
#print axioms StrichartzQuarticD2.exact_dim2_endpoints

end StrichartzQuarticD2
