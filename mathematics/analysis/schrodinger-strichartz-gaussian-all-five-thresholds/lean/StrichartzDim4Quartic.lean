import Mathlib.Algebra.QuadraticAlgebra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The actual radial oscillator fourth-order certificate at the revised
four-dimensional Gaussian Strichartz threshold. This file does not
claim C² Strichartz bounds, the full normal-Hessian gap or the quartic
in the nonradial dimensions. It computes the decisive §4 moment
coefficient for the entire forced real correction, not sampled t. -/
namespace StrichartzQuartic
open scoped BigOperators

-- Use the built-in quadratic algebra's exact, computable rational arithmetic.
abbrev Q15 := QuadraticAlgebra ℚ 15 0

abbrev RP := List (ℕ × ℚ)
def mulPoly (p q : RP) : RP :=
  p.flatMap fun x => q.map fun y => (x.1+y.1,x.2*y.2)

def P4 : RP := [(0,3),(1,-3),(2,1/2)]
def Q4 : RP := [(0,5),(1,-10),(2,5),(3,-5/6),(4,1/24)]

/-- Exact radial Gaussian rule in four dimensions: E_lambda[X^n] =
lambda^n(n+1)!, X=|x|². The basis polynomials are the actual Laguerre
L₂¹ and L₄¹ in the given proof. Products retain coefficients; no
external symbolic replay is trusted. -/
def moment4 {R : Type} [CommRing R] (j : ℚ →+* R) (l : R) (p : RP) : R :=
  (p.map fun x => j (x.2 * (Nat.factorial (x.1+1) : ℚ)) * l^x.1).sum

def bin2 {R : Type} [CommRing R] (j : ℚ →+* R) (x : R) :=
  j (1/2)*x*(x-1)
def bin3 {R : Type} [CommRing R] (j : ℚ →+* R) (x : R) :=
  j (1/6)*x*(x-1)*(x-2)
def bin4 {R : Type} [CommRing R] (j : ℚ →+* R) (x : R) :=
  j (1/24)*x*(x-1)*(x-2)*(x-3)

def pSquared : RP := mulPoly P4 P4
def pCubed : RP := mulPoly P4 pSquared
def pFourth : RP := mulPoly pSquared pSquared
def pq : RP := mulPoly P4 Q4
def p2q : RP := mulPoly pSquared Q4
def q2 : RP := mulPoly Q4 Q4

/-- Literal Section 4 formula specialized to its real d=4 radial
polarization, with Q=tL₄¹ and the Gaussian moment inputs expanded as
linear/quadratic polynomials in t. -/
def quartic4 {R : Type} [CommRing R] (j : ℚ →+* R) (l a b t : R) : R :=
  let s := a*b
  let aa := bin2 j a
  let c1 := a*moment4 j l P4
  let A := a^2*moment4 j l pSquared
  let c2 := a*t*moment4 j l Q4 + aa*moment4 j l pSquared
  let D := a^2*t*moment4 j l pq + a*aa*moment4 j l pCubed
  let E := a^2*t^2*moment4 j l q2 + 2*a*aa*t*moment4 j l p2q +
    aa^2*moment4 j l pFourth
  b*E + bin2 j b*(4*c1*D + A^2 + 2*c2^2) +
    6*bin3 j b*(c1^2*A + c1^2*c2) + 6*bin4 j b*c1^4 -
    s*(t^2*moment4 j 1 q2) - bin2 j s*(moment4 j 1 pSquared)^2

def coeffs4 {R : Type} [CommRing R] (j : ℚ →+* R) (l a b : R) : R × R × R :=
  let s := a*b
  let aa := bin2 j a
  let c1 := a*moment4 j l P4
  let A := a^2*moment4 j l pSquared
  let c20 := aa*moment4 j l pSquared
  let c21 := a*moment4 j l Q4
  let D0 := a*aa*moment4 j l pCubed
  let D1 := a^2*moment4 j l pq
  let E0 := aa^2*moment4 j l pFourth
  let E1 := 2*a*aa*moment4 j l p2q
  let E2 := a^2*moment4 j l q2
  let C := b*E0 + bin2 j b*(4*c1*D0 + A^2 + 2*c20^2) +
    6*bin3 j b*(c1^2*A+c1^2*c20) + 6*bin4 j b*c1^4 -
    bin2 j s*(moment4 j 1 pSquared)^2
  let L := b*E1 + bin2 j b*(4*c1*D1 + 4*c20*c21) + 6*bin3 j b*c1^2*c21
  let H := b*E2 + 2*bin2 j b*c21^2 - s*moment4 j 1 q2
  (C,L,H)

private lemma quartic4_as_quadratic {R : Type} [CommRing R] (j : ℚ →+* R) (l a b t : R) :
    quartic4 j l a b t =
      (coeffs4 j l a b).1 + (coeffs4 j l a b).2.1*t + (coeffs4 j l a b).2.2*t^2 := by
  unfold quartic4 coeffs4
  ring

private lemma map_moment4 {R S : Type} [CommRing R] [CommRing S]
    (g : R →+* S) (j : ℚ →+* R) (l : R) (p : RP) :
    g (moment4 j l p) = moment4 (g.comp j) (g l) p := by
  simp only [moment4, map_list_sum, List.map_map, Function.comp_def, RingHom.comp_apply,
    map_mul, map_pow]

private lemma map_coeffs4 {R S : Type} [CommRing R] [CommRing S]
    (g : R →+* S) (j : ℚ →+* R) (l a b : R) :
    let z := coeffs4 j l a b
    (g z.1,g z.2.1,g z.2.2) = coeffs4 (g.comp j) (g l) (g a) (g b) := by
  simp [coeffs4,bin2,bin3,bin4,map_moment4,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,
    RingHom.comp_apply]

noncomputable def sqrt15Map : Q15 →+* ℝ where
  toFun z := (z.re : ℝ)+(z.im : ℝ)*Real.sqrt 15
  map_zero' := by simp
  map_one' := by
    change ((1:ℚ):ℝ)+((0:ℚ):ℝ)*Real.sqrt 15 = 1
    norm_num
  map_add' x y := by simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring
  map_mul' x y := by
    have hs : (Real.sqrt 15)^2=15 := Real.sq_sqrt (by norm_num)
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Rat.cast_add,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_zero, zero_mul, zero_add, add_zero]
    linear_combination -(x.im:ℝ)*(y.im:ℝ)*hs

def lamQ : Q15 := ⟨2/11,1/11⟩
def aQ : Q15 := ⟨-2,1⟩
def bQ : Q15 := ⟨1/4,1/12⟩
def CQ : Q15 := ⟨-908284401/14172488, 56925261/3543122⟩
def LQ : Q15 := ⟨99011805/1771561, -24499650/1771561⟩
def HQ : Q15 := ⟨-22487755/1771561, 10939045/3543122⟩
def OQ : Q15 := ⟨-1459878402429/602594160872,46690168077/75324270109⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private lemma calc_coeffs :
    coeffs4 (algebraMap ℚ Q15) lamQ aQ bQ = (CQ,LQ,HQ) := by
  decide +kernel

private lemma embed_coeffs :
    (sqrt15Map CQ,sqrt15Map LQ,sqrt15Map HQ) =
      coeffs4 (algebraMap ℚ ℝ) (sqrt15Map lamQ) (sqrt15Map aQ) (sqrt15Map bQ) := by
  have h : (sqrt15Map.comp (algebraMap ℚ Q15)) = algebraMap ℚ ℝ := by
    apply RingHom.ext
    intro x
    change ((x:ℚ):ℝ)+((0:ℚ):ℝ)*Real.sqrt 15 = _
    simp
  simpa only [h,calc_coeffs] using map_coeffs4 sqrt15Map (algebraMap ℚ Q15) lamQ aQ bQ

private lemma sqrt15_bounds : (387298/100000:ℝ) < Real.sqrt 15 ∧
    Real.sqrt 15 < (387299/100000:ℝ) := by
  have hs : (Real.sqrt 15)^2=15 := Real.sq_sqrt (by norm_num)
  constructor
  · apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
    rw [hs]; norm_num
  · apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
    rw [hs]; norm_num

private lemma H_negative : sqrt15Map HQ < 0 := by
  have hs := sqrt15_bounds.2
  change ((-22487755/1771561:ℚ):ℝ) +
    ((10939045/3543122:ℚ):ℝ)*Real.sqrt 15 < 0
  push_cast
  linarith only [hs]

private lemma O_interval : (-22/1000:ℝ) < sqrt15Map OQ ∧
    sqrt15Map OQ < (-21/1000:ℝ) := by
  have hs := sqrt15_bounds
  change (-22/1000:ℝ) < ((-1459878402429/602594160872:ℚ):ℝ) +
    ((46690168077/75324270109:ℚ):ℝ)*Real.sqrt 15 ∧
    ((-1459878402429/602594160872:ℚ):ℝ) +
    ((46690168077/75324270109:ℚ):ℝ)*Real.sqrt 15 < (-21/1000:ℝ)
  push_cast
  constructor <;> linarith [hs.1,hs.2]

/-- The complex radial correction uses the paper's true complex
modulus squares. Matrix-free spelling of c₂, D, and E into their
real/imaginary parts; the null input representative P itself is real. -/
noncomputable def quartic4Complex (l a b : ℝ) (t : ℂ) : ℝ :=
  let j := algebraMap ℚ ℝ
  let s := a*b
  let aa := bin2 j a
  let c1 := a*moment4 j l P4
  let A := a^2*moment4 j l pSquared
  let c2r := a*t.re*moment4 j l Q4 + aa*moment4 j l pSquared
  let c2i := a*t.im*moment4 j l Q4
  let DRe := a^2*t.re*moment4 j l pq + a*aa*moment4 j l pCubed
  let E := a^2*(t.re^2+t.im^2)*moment4 j l q2 + 2*a*aa*t.re*moment4 j l p2q +
    aa^2*moment4 j l pFourth
  b*E + bin2 j b*(4*c1*DRe + A^2 + 2*(c2r^2+c2i^2)) +
    6*bin3 j b*(c1^2*A+c1^2*c2r) + 6*bin4 j b*c1^4 -
    s*((t.re^2+t.im^2)*moment4 j 1 q2) - bin2 j s*(moment4 j 1 pSquared)^2

private lemma complex_decompose (l a b : ℝ) (t : ℂ) :
    quartic4Complex l a b t =
      quartic4 (algebraMap ℚ ℝ) l a b t.re +
        (coeffs4 (algebraMap ℚ ℝ) l a b).2.2*t.im^2 := by
  unfold quartic4Complex quartic4 coeffs4
  ring

/-- Exact optimized fourth-order coefficient in the paper's d=4
radial oscillator sector, maximizing over every complex amplitude of the
actual forced Laguerre mode. It gives the asserted interval and a
strictly negative quartic, not one test amplitude or the uncorrected
choice Q=0. The analytic reduction that all forcing lies in this
sector belongs to the preceding manuscript sections. -/
theorem optimized_dim4_radial_quartic :
    let lam : ℝ := (2+Real.sqrt 15)/11
    let a : ℝ := Real.sqrt 15-2
    let b : ℝ := (3+Real.sqrt 15)/12
    let V : ℝ := -1459878402429/602594160872+
      46690168077/75324270109*Real.sqrt 15
    ((∀ t : ℂ, quartic4Complex lam a b t ≤ V) ∧
      (∃ t : ℂ, quartic4Complex lam a b t = V) ∧
      (-22/1000:ℝ) < V ∧ V < (-21/1000:ℝ)) := by
  have hl : sqrt15Map lamQ = (2+Real.sqrt 15)/11 := by
    change ((2/11:ℚ):ℝ)+((1/11:ℚ):ℝ)*Real.sqrt 15 = _
    push_cast
    ring
  have ha : sqrt15Map aQ = Real.sqrt 15-2 := by
    change ((-2:ℚ):ℝ)+((1:ℚ):ℝ)*Real.sqrt 15 = _
    push_cast
    ring
  have hb : sqrt15Map bQ = (3+Real.sqrt 15)/12 := by
    change ((1/4:ℚ):ℝ)+((1/12:ℚ):ℝ)*Real.sqrt 15 = _
    push_cast
    ring
  have ho : sqrt15Map OQ =
      (-1459878402429/602594160872:ℝ)+46690168077/75324270109*Real.sqrt 15 := by
    change ((-1459878402429/602594160872:ℚ):ℝ) +
      ((46690168077/75324270109:ℚ):ℝ)*Real.sqrt 15 = _
    push_cast
    ring
  dsimp only
  rw [← hl, ← ha, ← hb, ← ho]
  let C := sqrt15Map CQ
  let L := sqrt15Map LQ
  let H := sqrt15Map HQ
  let O := sqrt15Map OQ
  have hH : H < 0 := H_negative
  have hEq : 4*H*(C-O)=L^2 := by
    let y := Real.sqrt 15
    have hy : y^2=15 := Real.sq_sqrt (by norm_num)
    change 4*(((-22487755/1771561:ℚ):ℝ) + ((10939045/3543122:ℚ):ℝ)*y) *
      (((-908284401/14172488:ℚ):ℝ) + ((56925261/3543122:ℚ):ℝ)*y -
        (((-1459878402429/602594160872:ℚ):ℝ)+((46690168077/75324270109:ℚ):ℝ)*y)) =
        (((99011805/1771561:ℚ):ℝ)+((-24499650/1771561:ℚ):ℝ)*y)^2
    push_cast
    linear_combination
      (4*(10939045/3543122:ℝ)*(56925261/3543122-46690168077/75324270109)-
        (-24499650/1771561:ℝ)^2)*hy
  have hT : ∀ t : ℝ,
      quartic4 (algebraMap ℚ ℝ) (sqrt15Map lamQ) (sqrt15Map aQ) (sqrt15Map bQ) t =
        O+H*(t+L/(2*H))^2 := by
    intro t
    rw [quartic4_as_quadratic, ← embed_coeffs]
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
      quartic4Complex (sqrt15Map lamQ) (sqrt15Map aQ) (sqrt15Map bQ) t =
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

#print axioms StrichartzQuartic.optimized_dim4_radial_quartic
end StrichartzQuartic
