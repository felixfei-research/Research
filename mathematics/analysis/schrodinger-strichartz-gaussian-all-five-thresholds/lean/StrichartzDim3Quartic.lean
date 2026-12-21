import Mathlib.Algebra.QuadraticAlgebra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact three-dimensional radial fourth-order coefficient for the revised
Gaussian Strichartz threshold, Section 4. The analytic reduction from the
full normal space and the conversion from the spatial integral to radial
coordinates are not claimed here. The normalized radial monomial integral
and every complex correction amplitude in the forced mode are checked. -/
namespace StrichartzQuarticD3
open scoped BigOperators

-- Use the built-in quadratic algebra's exact, computable rational arithmetic.
abbrev Q7 := QuadraticAlgebra ℚ 7 0

abbrev RP := List (ℕ × ℚ)
def mulPoly (p q : RP) : RP :=
  p.flatMap fun x => q.map fun y => (x.1+y.1,x.2*y.2)

def P3 : RP := [(0,15/8),(1,-5/2),(2,1/2)]
def Q3 : RP := [(0,315/128),(1,-105/16),(2,63/16),(3,-3/4),(4,1/24)]

def poch3 : ℕ → ℚ
  | 0 => 1
  | n+1 => (3/2+(n:ℚ)) * poch3 n

/-- E_lambda[X^n] = lambda^n (3/2)_n in dimension three with X=|x|².
The basis polynomials are the actual L₂ and L₄ of index 1/2.
The normalized radial integral is checked independently below. -/
def moment3 {R : Type} [CommRing R] (j : ℚ →+* R) (l : R) (p : RP) : R :=
  (p.map fun x => j (x.2 * poch3 x.1) * l^x.1).sum

def bin2 {R : Type} [CommRing R] (j : ℚ →+* R) (x : R) :=
  j (1/2)*x*(x-1)
def bin3 {R : Type} [CommRing R] (j : ℚ →+* R) (x : R) :=
  j (1/6)*x*(x-1)*(x-2)
def bin4 {R : Type} [CommRing R] (j : ℚ →+* R) (x : R) :=
  j (1/24)*x*(x-1)*(x-2)*(x-3)

def pSquared : RP := mulPoly P3 P3
def pCubed : RP := mulPoly P3 pSquared
def pFourth : RP := mulPoly pSquared pSquared
def pq : RP := mulPoly P3 Q3
def p2q : RP := mulPoly pSquared Q3
def q2 : RP := mulPoly Q3 Q3

/-- Literal Section 4 formula specialized to its real d=3 radial
polarization, with Q=tL₄¹⁄² and the Gaussian moment inputs expanded as
linear/quadratic polynomials in t. -/
def quartic3 {R : Type} [CommRing R] (j : ℚ →+* R) (l a b t : R) : R :=
  let s := a*b
  let aa := bin2 j a
  let c1 := a*moment3 j l P3
  let A := a^2*moment3 j l pSquared
  let c2 := a*t*moment3 j l Q3 + aa*moment3 j l pSquared
  let D := a^2*t*moment3 j l pq + a*aa*moment3 j l pCubed
  let E := a^2*t^2*moment3 j l q2 + 2*a*aa*t*moment3 j l p2q +
    aa^2*moment3 j l pFourth
  b*E + bin2 j b*(4*c1*D + A^2 + 2*c2^2) +
    6*bin3 j b*(c1^2*A + c1^2*c2) + 6*bin4 j b*c1^4 -
    s*(t^2*moment3 j 1 q2) - bin2 j s*(moment3 j 1 pSquared)^2

def coeffs3 {R : Type} [CommRing R] (j : ℚ →+* R) (l a b : R) : R × R × R :=
  let s := a*b
  let aa := bin2 j a
  let c1 := a*moment3 j l P3
  let A := a^2*moment3 j l pSquared
  let c20 := aa*moment3 j l pSquared
  let c21 := a*moment3 j l Q3
  let D0 := a*aa*moment3 j l pCubed
  let D1 := a^2*moment3 j l pq
  let E0 := aa^2*moment3 j l pFourth
  let E1 := 2*a*aa*moment3 j l p2q
  let E2 := a^2*moment3 j l q2
  let C := b*E0 + bin2 j b*(4*c1*D0 + A^2 + 2*c20^2) +
    6*bin3 j b*(c1^2*A+c1^2*c20) + 6*bin4 j b*c1^4 -
    bin2 j s*(moment3 j 1 pSquared)^2
  let L := b*E1 + bin2 j b*(4*c1*D1 + 4*c20*c21) + 6*bin3 j b*c1^2*c21
  let H := b*E2 + 2*bin2 j b*c21^2 - s*moment3 j 1 q2
  (C,L,H)

private lemma quartic3_as_quadratic {R : Type} [CommRing R] (j : ℚ →+* R) (l a b t : R) :
    quartic3 j l a b t =
      (coeffs3 j l a b).1 + (coeffs3 j l a b).2.1*t + (coeffs3 j l a b).2.2*t^2 := by
  unfold quartic3 coeffs3
  ring

private lemma map_moment3 {R S : Type} [CommRing R] [CommRing S]
    (g : R →+* S) (j : ℚ →+* R) (l : R) (p : RP) :
    g (moment3 j l p) = moment3 (g.comp j) (g l) p := by
  simp only [moment3, map_list_sum, List.map_map, Function.comp_def, RingHom.comp_apply,
    map_mul, map_pow]

private lemma map_coeffs3 {R S : Type} [CommRing R] [CommRing S]
    (g : R →+* S) (j : ℚ →+* R) (l a b : R) :
    let z := coeffs3 j l a b
    (g z.1,g z.2.1,g z.2.2) = coeffs3 (g.comp j) (g l) (g a) (g b) := by
  simp [coeffs3,bin2,bin3,bin4,map_moment3,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,
    RingHom.comp_apply]

noncomputable def sqrt7Map : Q7 →+* ℝ where
  toFun z := (z.re : ℝ)+(z.im : ℝ)*Real.sqrt 7
  map_zero' := by simp
  map_one' := by
    change ((1:ℚ):ℝ)+((0:ℚ):ℝ)*Real.sqrt 7 = 1
    norm_num
  map_add' x y := by simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring
  map_mul' x y := by
    have hs : (Real.sqrt 7)^2=7 := Real.sq_sqrt (by norm_num)
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Rat.cast_add,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_zero, zero_mul, zero_add, add_zero]
    linear_combination -(x.im:ℝ)*(y.im:ℝ)*hs

def lamQ : Q7 := ⟨3/19,2/19⟩
def aQ : Q7 := ⟨-3,2⟩
def bQ : Q7 := ⟨2/9,1/9⟩
def CQ : Q7 := ⟨-4831128175/376367048, 845491425/188183524⟩
def LQ : Q7 := ⟨8959839315/752734096, -3124276365/752734096⟩
def HQ : Q7 := ⟨-1098034455/376367048, 736063335/752734096⟩
def OQ : Q7 := ⟨-5155982813995/8282915011232,495208712385/4141457505616⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2500000 in
private lemma calc_coeffs :
    coeffs3 (algebraMap ℚ Q7) lamQ aQ bQ = (CQ,LQ,HQ) := by
  decide +kernel

private lemma embed_coeffs :
    (sqrt7Map CQ,sqrt7Map LQ,sqrt7Map HQ) =
      coeffs3 (algebraMap ℚ ℝ) (sqrt7Map lamQ) (sqrt7Map aQ) (sqrt7Map bQ) := by
  have h : (sqrt7Map.comp (algebraMap ℚ Q7)) = algebraMap ℚ ℝ := by
    apply RingHom.ext
    intro x
    change ((x:ℚ):ℝ)+((0:ℚ):ℝ)*Real.sqrt 7 = _
    simp
  simpa only [h,calc_coeffs] using map_coeffs3 sqrt7Map (algebraMap ℚ Q7) lamQ aQ bQ

private lemma sqrt7_bounds : (264575/100000:ℝ) < Real.sqrt 7 ∧
    Real.sqrt 7 < (264576/100000:ℝ) := by
  have hs : (Real.sqrt 7)^2=7 := Real.sq_sqrt (by norm_num)
  constructor
  · apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
    rw [hs]; norm_num
  · apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
    rw [hs]; norm_num

private lemma H_negative : sqrt7Map HQ < 0 := by
  have hs := sqrt7_bounds.2
  change ((-1098034455/376367048:ℚ):ℝ) +
    ((736063335/752734096:ℚ):ℝ)*Real.sqrt 7 < 0
  push_cast
  linarith only [hs]

private lemma O_interval : (-307/1000:ℝ) < sqrt7Map OQ ∧
    sqrt7Map OQ < (-306/1000:ℝ) := by
  have hs := sqrt7_bounds
  change (-307/1000:ℝ) < ((-5155982813995/8282915011232:ℚ):ℝ) +
    ((495208712385/4141457505616:ℚ):ℝ)*Real.sqrt 7 ∧
    ((-5155982813995/8282915011232:ℚ):ℝ) +
    ((495208712385/4141457505616:ℚ):ℝ)*Real.sqrt 7 < (-306/1000:ℝ)
  push_cast
  constructor <;> linarith [hs.1,hs.2]

/-- The complex radial correction uses the paper's true complex
modulus squares. Matrix-free spelling of c₂, D, and E into their
real/imaginary parts; the null input representative P itself is real. -/
noncomputable def quartic3Complex (l a b : ℝ) (t : ℂ) : ℝ :=
  let j := algebraMap ℚ ℝ
  let s := a*b
  let aa := bin2 j a
  let c1 := a*moment3 j l P3
  let A := a^2*moment3 j l pSquared
  let c2r := a*t.re*moment3 j l Q3 + aa*moment3 j l pSquared
  let c2i := a*t.im*moment3 j l Q3
  let DRe := a^2*t.re*moment3 j l pq + a*aa*moment3 j l pCubed
  let E := a^2*(t.re^2+t.im^2)*moment3 j l q2 + 2*a*aa*t.re*moment3 j l p2q +
    aa^2*moment3 j l pFourth
  b*E + bin2 j b*(4*c1*DRe + A^2 + 2*(c2r^2+c2i^2)) +
    6*bin3 j b*(c1^2*A+c1^2*c2r) + 6*bin4 j b*c1^4 -
    s*((t.re^2+t.im^2)*moment3 j 1 q2) - bin2 j s*(moment3 j 1 pSquared)^2

private lemma complex_decompose (l a b : ℝ) (t : ℂ) :
    quartic3Complex l a b t =
      quartic3 (algebraMap ℚ ℝ) l a b t.re +
        (coeffs3 (algebraMap ℚ ℝ) l a b).2.2*t.im^2 := by
  unfold quartic3Complex quartic3 coeffs3
  ring

/-- Exact optimized fourth-order coefficient in the paper's d=3
radial oscillator sector, maximizing over every complex amplitude of the
actual forced Laguerre mode. It gives the asserted interval and a
strictly negative quartic, not one test amplitude or the uncorrected
choice Q=0. The analytic reduction that all forcing lies in this
sector belongs to the preceding manuscript sections. -/
theorem optimized_dim3_radial_quartic :
    let lam : ℝ := (3+2*Real.sqrt 7)/19
    let a : ℝ := 2*Real.sqrt 7-3
    let b : ℝ := (2+Real.sqrt 7)/9
    let V : ℝ := -5155982813995/8282915011232+
      495208712385/4141457505616*Real.sqrt 7
    ((∀ t : ℂ, quartic3Complex lam a b t ≤ V) ∧
      (∃ t : ℂ, quartic3Complex lam a b t = V) ∧
      (-307/1000:ℝ) < V ∧ V < (-306/1000:ℝ)) := by
  have hl : sqrt7Map lamQ = (3+2*Real.sqrt 7)/19 := by
    change ((3/19:ℚ):ℝ)+((2/19:ℚ):ℝ)*Real.sqrt 7 = _
    push_cast
    ring
  have ha : sqrt7Map aQ = 2*Real.sqrt 7-3 := by
    change ((-3:ℚ):ℝ)+((2:ℚ):ℝ)*Real.sqrt 7 = _
    push_cast
    ring
  have hb : sqrt7Map bQ = (2+Real.sqrt 7)/9 := by
    change ((2/9:ℚ):ℝ)+((1/9:ℚ):ℝ)*Real.sqrt 7 = _
    push_cast
    ring
  have ho : sqrt7Map OQ =
      (-5155982813995/8282915011232:ℝ)+495208712385/4141457505616*Real.sqrt 7 := by
    change ((-5155982813995/8282915011232:ℚ):ℝ) +
      ((495208712385/4141457505616:ℚ):ℝ)*Real.sqrt 7 = _
    push_cast
    ring
  dsimp only
  rw [← hl, ← ha, ← hb, ← ho]
  let C := sqrt7Map CQ
  let L := sqrt7Map LQ
  let H := sqrt7Map HQ
  let O := sqrt7Map OQ
  have hH : H < 0 := H_negative
  have hEq : 4*H*(C-O)=L^2 := by
    let y := Real.sqrt 7
    have hy : y^2=7 := Real.sq_sqrt (by norm_num)
    change 4*(((-1098034455/376367048:ℚ):ℝ) + ((736063335/752734096:ℚ):ℝ)*y) *
      (((-4831128175/376367048:ℚ):ℝ) + ((845491425/188183524:ℚ):ℝ)*y -
        (((-5155982813995/8282915011232:ℚ):ℝ)+((495208712385/4141457505616:ℚ):ℝ)*y)) =
        (((8959839315/752734096:ℚ):ℝ)+((-3124276365/752734096:ℚ):ℝ)*y)^2
    push_cast
    linear_combination
      (4*(736063335/752734096:ℝ)*(845491425/188183524-495208712385/4141457505616)-
        (-3124276365/752734096:ℝ)^2)*hy
  have hT : ∀ t : ℝ,
      quartic3 (algebraMap ℚ ℝ) (sqrt7Map lamQ) (sqrt7Map aQ) (sqrt7Map bQ) t =
        O+H*(t+L/(2*H))^2 := by
    intro t
    rw [quartic3_as_quadratic, ← embed_coeffs]
    change C+L*t+H*t^2 = O+H*(t+L/(2*H))^2
    have hNz : H ≠ 0 := ne_of_lt hH
    have hc : C = O+L^2/(4*H) := by
      have hn : (4*H:ℝ) ≠ 0 := mul_ne_zero (by norm_num) hNz
      have hh : C-O = L^2/(4*H) := (eq_div_iff hn).2 (by linear_combination hEq)
      linarith only [hh]
    rw [hc]
    field_simp
    <;> ring
  have hTcomplex : ∀ t : ℂ,
      quartic3Complex (sqrt7Map lamQ) (sqrt7Map aQ) (sqrt7Map bQ) t =
        O+H*(t.re+L/(2*H))^2+H*t.im^2 := by
    intro t
    rw [complex_decompose, hT, ← embed_coeffs]
  refine ⟨?_,?_,O_interval⟩
  · intro t
    rw [hTcomplex]
    have hr := mul_nonpos_of_nonpos_of_nonneg hH.le (sq_nonneg (t.re+L/(2*H)))
    have hi := mul_nonpos_of_nonpos_of_nonneg hH.le (sq_nonneg t.im)
    linarith only [hr,hi]
  · refine ⟨(((-L/(2*H)):ℝ):ℂ),?_⟩
    rw [hTcomplex]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    ring

open Set MeasureTheory

private theorem gamma_three_halves (n : ℕ) :
    Real.Gamma ((3/2:ℝ)+(n:ℝ)) = (poch3 n : ℝ)*Real.Gamma (3/2) := by
  induction n with
  | zero => norm_num [poch3]
  | succ n ih =>
    have hz : (3/2:ℝ)+(n:ℝ) ≠ 0 := (by positivity : 0 < (3/2:ℝ)+(n:ℝ)).ne'
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hz, ih, poch3]
    push_cast <;> ring

private theorem radial_integral (l : ℝ) (hl : 0 < l) (n : ℕ) :
    (∫ x : ℝ in Ioi 0, x^n * x^(1/2:ℝ) * Real.exp (-(l⁻¹*x))) =
      l^((3/2:ℝ)+(n:ℝ))*Real.Gamma ((3/2:ℝ)+(n:ℝ)) := by
  calc
    _ = ∫ x : ℝ in Ioi 0, x^(((3/2:ℝ)+(n:ℝ))-1)*Real.exp (-(l⁻¹*x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change x^n * x^(1/2:ℝ) * Real.exp (-(l⁻¹*x)) =
        x^(((3/2:ℝ)+(n:ℝ))-1) * Real.exp (-(l⁻¹*x))
      rw [show (3/2:ℝ)+(n:ℝ)-1 = (n:ℝ)+1/2 by ring,
        Real.rpow_add hx, Real.rpow_natCast]
    _ = _ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi
        (a := (3/2:ℝ)+(n:ℝ)) (by positivity) (inv_pos.mpr hl)]
      simp only [one_div, inv_inv]

/-- Actual normalized monomial moments of the radial variable X rather
than an assumed moment table. The radial Jacobian in X contributes
X^(1/2) when d=3. -/
theorem radial_monomial_moment (l : ℝ) (hl : 0<l) (n : ℕ) :
    (∫ x : ℝ in Ioi 0, x^n * x^(1/2:ℝ) * Real.exp (-(l⁻¹*x))) /
      (∫ x : ℝ in Ioi 0, x^(1/2:ℝ) * Real.exp (-(l⁻¹*x))) =
      (poch3 n : ℝ)*l^n := by
  have h0 := radial_integral l hl 0
  simp only [pow_zero, one_mul, Nat.cast_zero, add_zero] at h0
  rw [radial_integral l hl n, h0, gamma_three_halves n, Real.rpow_add hl, Real.rpow_natCast]
  have hl3 : l^(3/2:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hl _).ne'
  have hG : Real.Gamma (3/2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 3/2)).ne'
  apply (div_eq_iff (mul_ne_zero hl3 hG)).2
  ring

#print axioms StrichartzQuarticD3.radial_monomial_moment

#print axioms StrichartzQuarticD3.optimized_dim3_radial_quartic
end StrichartzQuarticD3
