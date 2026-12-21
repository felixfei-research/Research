import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Set Filter MeasureTheory
open scoped Topology
namespace ChasmanFreePlate
noncomputable section

def reduced (m K τ ω ρ A B q : ℝ) : ℝ :=
  K * q ^ 2 + τ * (A ^ 2 + m * B ^ 2) - ω * ρ ^ 2

def density (m c τ ω ρ A B q p : ℝ) : ℝ :=
  (p - c * q) ^ 2 + reduced m ((m-c)*(3+c)) τ ω ρ A B q

private theorem comparison13
    {r s D m K τ ω A B q z x : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s) (hsD : s < D)
    (hm : D / 4 ≤ m) (hK : K ≤ D ^ 2 / 4)
    (hτ : s / (D - s) ≤ τ / s) (hω : ω = s * (s + τ))
    (hA : 0 < A) (hB : 0 < B) (hq : 0 < q)
    (hz : z = s * r ^ 2 / D) (hx : x = r * q / B)
    (hBA : A = B - r * q) (hxb : x ≤ z / (1 - z/2)) :
    K * q ^ 2 / r < τ * m * B * q + ω * (r*B) * A := by
  have hD : 0 < D := lt_trans hs hsD
  have hz0 : 0 < z := by rw [hz]; positivity
  have hsr : s * r ^ 2 ≤ s := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ r from hr.le)]
    simpa using mul_le_mul_of_nonneg_left hr2 hs.le
  have hzD : z * D ≤ s := by
    rw [hz, div_mul_cancel₀ _ hD.ne']; exact hsr
  have hz1 : z < 1 := by
    have := (lt_div_iff₀ hD).2 (lt_of_le_of_lt hzD hsD)
    simpa [hD.ne'] using this
  have hhalf : 0 < 1 - z/2 := by linarith
  have hden : 0 < 1 - z := by linarith
  have hds : 0 < D - s := sub_pos.mpr hsD
  have hxb' := (div_le_div_iff₀ hB hhalf).mp (hx ▸ hxb)
  have hxb'' := mul_le_mul_of_nonneg_right hxb' hD.le
  have heq : z*B*D = s*r^2*B := by rw [hz]; field_simp [hD.ne'] <;> ring
  rw [heq] at hxb''
  have hqcap : q ≤ s*r*B/(D*(1-z/2)) := by
    apply (le_div_iff₀ (mul_pos hD hhalf)).2
    apply (mul_le_mul_iff_right₀ hr).mp
    convert hxb'' using 1 <;> ring
  have hqeq : q ^ 2 ≤ (s*r*B/(D*(1-z/2))) ^ 2 :=
    pow_le_pow_left₀ hq.le hqcap 2
  have hupper :
      K * q^2/r ≤ s^2*r*B^2/(4*(1-z/2)^2) := by
    calc
      K * q^2/r ≤ (D^2/4) * q^2/r := by gcongr
      _ ≤ (D^2/4)*(s*r*B/(D*(1-z/2)))^2/r := by gcongr
      _ = _ := by field_simp [hr.ne', hD.ne', hhalf.ne'] <;> ring
  have hstrict :
      s^2*r*B^2/(4*(1-z/2)^2) < s^2*r*B^2/(4*(1-z)) := by
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    nlinarith [sq_pos_of_pos hz0]
  have hτ0 : 0 < τ := by
    have h : 0 < τ/s := (div_pos hs hds).trans_le hτ
    exact (div_pos_iff.mp h).elim And.left (fun h' => (not_lt_of_ge hs.le h'.2).elim)
  have hτz : z / (1-z) ≤ τ / s := by
    apply le_trans _ hτ
    apply (div_le_div_iff₀ hden hds).2
    nlinarith only [hzD]
  have hτlower : s*z/(1-z) ≤ τ := by
    have h := mul_le_mul_of_nonneg_left hτz hs.le
    convert h using 1 <;> field_simp [hs.ne', hden.ne'] <;> ring
  have hωlower : s^2/(1-z) ≤ ω := by
    rw [hω]
    have h := mul_le_mul_of_nonneg_left hτlower hs.le
    have he : s^2/(1-z) = s*(s+s*z/(1-z)) := by
      field_simp [hden.ne'] <;> ring
    rw [he]
    linarith
  have hb1 : τ*m*B*q ≥ (s^2*r*B^2/(1-z))*(x/4) := by
    calc
      (s^2*r*B^2/(1-z))*(x/4)
        = (s*z/(1-z))*(D/4)*B*q := by
          rw [hz,hx]; field_simp [hD.ne', hden.ne', hB.ne'] <;> ring
      _ ≤ τ*m*B*q := by gcongr
  have hb2 : ω*(r*B)*A ≥ (s^2*r*B^2/(1-z))*(1-x) := by
    calc
      (s^2*r*B^2/(1-z))*(1-x) = (s^2/(1-z))*(r*B)*A := by
        rw [hx,hBA]; field_simp [hden.ne', hB.ne'] <;> ring
      _ ≤ ω*(r*B)*A := by gcongr
  have hx1 : x ≤ 1 := by
    rw [hx]; apply (div_le_iff₀ hB).2
    nlinarith only [hBA,hA]
  have hsum : s^2*r*B^2/(4*(1-z)) ≤ τ*m*B*q+ω*(r*B)*A := by
    calc
      s^2*r*B^2/(4*(1-z))
        = (s^2*r*B^2/(1-z))*(1/4) := by
          field_simp [hden.ne'] <;> ring
      _ ≤ (s^2*r*B^2/(1-z))*(x/4+(1-x)) := by
        gcongr
        linarith
      _ ≤ _ := by rw [mul_add]; linarith only [hb1,hb2]
  exact hupper.trans_lt (hstrict.trans_le hsum)

/-- Equation (12)–(13) in the paper: the interior reduced energy decreases
throughout the open unit interval under the explicit analytic facts (5),(10),(11). -/
theorem interior_density_derivative_neg
    {r s m c τ ω : ℝ} {ρ A B q p qdot : ℝ → ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hm : 1 ≤ m)
    (hc0 : -1 < c) (hc1 : c < m)
    (hs : 0 < s) (hsD : s < m+3)
    (hτ0 : 0 < τ) (hτ : s/(m+3-s) ≤ τ/s)
    (hω : ω = s*(s+τ))
    (hρ' : HasDerivAt ρ (A r) r)
    (hA' : HasDerivAt A (p r) r)
    (hB' : HasDerivAt B (-q r) r)
    (hq' : HasDerivAt q (qdot r) r)
    (hρ : ρ r = r*B r) (hA : 0 < A r)
    (hB : 0 < B r) (hqr : 0 < q r)
    (hBA : A r = B r-r*q r)
    (hh : p r < m*q r)
    (hqrel : qdot r = -(p r+2*q r)/r)
    (hqb : qdot r ≤ q r/r)
    (hxb : r*q r/B r ≤ (s*r^2/(m+3))/(1-(s*r^2/(m+3))/2)) :
    deriv (fun x => reduced m ((m-c)*(3+c)) τ ω (ρ x) (A x) (B x) (q x)) r < 0 := by
  let K := (m-c)*(3+c)
  have hK0 : 0 < K := mul_pos (sub_pos.mpr hc1) (by linarith)
  have hK : K ≤ (m+3)^2 / 4 := by
    dsimp [K]; nlinarith [sq_nonneg ((m-c)-(3+c))]
  have hω0 : 0 < ω := by rw [hω]; positivity
  have hd := (((hq'.pow 2).const_mul K).add
    (((hA'.pow 2).add ((hB'.pow 2).const_mul m)).const_mul τ)).sub
      ((hρ'.pow 2).const_mul ω)
  change deriv (fun x => reduced m K τ ω (ρ x) (A x) (B x) (q x)) r < 0
  unfold reduced
  have hd0 : HasDerivAt
      (fun x => K*q x^2+τ*(A x^2+m*B x^2)-ω*ρ x^2)
      (2*(K*q r*qdot r+τ*(A r*p r-m*B r*q r)-ω*ρ r*A r)) r := by
    convert hd using 1 <;> simp [Pi.pow_apply, Pi.add_apply, Pi.sub_apply] <;> ring
  rw [hd0.deriv]
  suffices ht : K*q r*qdot r+τ*(A r*p r-m*B r*q r)-ω*ρ r*A r<0 by linarith
  by_cases hn : qdot r ≤ 0
  · have hterm : A r*p r-m*B r*q r ≤ 0 := by
      have hAB : A r ≤ B r := by linarith only [hBA,mul_pos hr hqr]
      calc
        A r*p r-m*B r*q r ≤ A r*(m*q r)-m*B r*q r := by gcongr
        _ ≤ 0 := by
          have hb := mul_le_mul_of_nonneg_right hAB (show 0 ≤ m*q r by positivity)
          linarith only [hb]
    have hqneg := mul_nonpos_of_nonneg_of_nonpos (mul_pos hK0 hqr).le hn
    have hρpos : 0 < ρ r := by rw [hρ]; positivity
    have hmass := mul_pos (mul_pos hω0 hρpos) hA
    have htent := mul_nonpos_of_nonneg_of_nonpos hτ0.le hterm
    linarith only [hqneg, hmass, htent]
  · have hn' : 0 < qdot r := lt_of_not_ge hn
    have hp0 : p r < 0 := by
      have htmp : 0 < -(p r+2*q r)/r := by rwa [hqrel] at hn'
      have htmp2 : 0 < -(p r+2*q r) := (div_pos_iff.mp htmp).elim And.left (fun h => (not_lt_of_ge hr.le h.2).elim)
      linarith
    have hleft : K*q r*qdot r ≤ K*(q r)^2/r := by
      calc
        K*q r*qdot r ≤ K*q r*(q r/r) := by gcongr
        _ = _ := by ring
    have hright : τ*(A r*p r-m*B r*q r) ≤ -(τ*m*B r*q r) := by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (mul_pos hτ0 hA).le hp0.le]
    have hc13 := comparison13 hr hr1 hs hsD (show (m+3)/4 ≤ m by linarith)
      hK hτ hω hA hB hqr rfl rfl hBA hxb
    rw [← hρ] at hc13
    linarith only [hleft, hright, hc13]


/-- Explicit nonnegative-Poisson exterior: q=q₁r^(-c-2), B=B₁−q₁(1−r^(-c-1))/(1+c). -/
def positiveFactor (c r : ℝ) : ℝ := Real.exp ((-c-1)*Real.log r)

def posB (B1 q1 c r : ℝ) : ℝ := B1-q1/(1+c)*(1-positiveFactor c r)
def posQ (q1 c r : ℝ) : ℝ := q1 * positiveFactor c r / r
def posA (B1 q1 c r : ℝ) : ℝ := posB B1 q1 c r - r*posQ q1 c r
def posRho (B1 q1 c r : ℝ) : ℝ := r*posB B1 q1 c r

theorem positiveFactor_eq_rpow {c r : ℝ} (hr : 0 < r) :
    positiveFactor c r = r ^ (-c-1) := by
  rw [Real.rpow_def_of_pos hr]; unfold positiveFactor; rw [mul_comm]

theorem posQ_eq_rpow {q1 c r : ℝ} (hr : 0 < r) :
    posQ q1 c r = q1*r^(-c-2) := by
  have h : r^(-c-1) = r^(-c-2)*r := by
    rw [show -c-1 = (-c-2)+1 by ring, Real.rpow_add hr, Real.rpow_one]
  rw [posQ,positiveFactor_eq_rpow hr,h]; field_simp [hr.ne']

private theorem hasDerivAt_posFactor {c r : ℝ} (hr : 0 < r) :
    HasDerivAt (positiveFactor c) ((-c-1)*positiveFactor c r/r) r := by
  unfold positiveFactor
  convert (((Real.hasDerivAt_log hr.ne').const_mul (-c-1)).exp) using 1 <;> ring

private theorem pos_derivatives {B1 q1 c r : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    HasDerivAt (posB B1 q1 c) (-posQ q1 c r) r ∧
    HasDerivAt (posQ q1 c) ((-c-2)*posQ q1 c r/r) r ∧
    HasDerivAt (posA B1 q1 c) (c*posQ q1 c r) r ∧
    HasDerivAt (posRho B1 q1 c) (posA B1 q1 c r) r := by
  have hc' : 1+c ≠ 0 := (by linarith : 0 < 1+c).ne'
  have hL := hasDerivAt_posFactor (c := c) hr
  have hB : HasDerivAt (posB B1 q1 c) (-posQ q1 c r) r := by
    unfold posB posQ
    convert (hasDerivAt_const r B1).sub
      (((hasDerivAt_const r (1:ℝ)).sub hL).const_mul (q1/(1+c))) using 1 <;>
      field_simp [hr.ne',hc'] <;> ring
  have hQ : HasDerivAt (posQ q1 c) ((-c-2)*posQ q1 c r/r) r := by
    unfold posQ
    convert (hL.const_mul q1).div (hasDerivAt_id r) hr.ne' using 1 <;> simp [id] <;>
      field_simp [hr.ne'] <;> ring
  have hA : HasDerivAt (posA B1 q1 c) (c*posQ q1 c r) r := by
    unfold posA
    convert hB.sub ((hasDerivAt_id r).mul hQ) using 1 <;> simp [id] <;>
      field_simp [hr.ne'] <;> ring
  have hρ : HasDerivAt (posRho B1 q1 c) (posA B1 q1 c r) r := by
    unfold posRho posA
    convert ((hasDerivAt_id r).mul hB) using 1 <;> simp [id] <;> ring
  exact ⟨hB,hQ,hA,hρ⟩

private theorem pos_state {B1 q1 c r : ℝ}
    (hr : 1 ≤ r) (hc : 0 ≤ c) (hq1 : 0 < q1) (hA1 : q1 < B1) :
    0 < posQ q1 c r ∧ 0 < posA B1 q1 c r ∧ posA B1 q1 c r < posB B1 q1 c r := by
  have hr0 : 0 < r := by linarith
  have hden : 0 < 1+c := by linarith
  have hQ : 0 < posQ q1 c r := by unfold posQ positiveFactor; positivity
  have hL : positiveFactor c r ≤ 1 := by
    unfold positiveFactor
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_nonneg hr))
  have he : posA B1 q1 c r = B1-q1 + (c*q1/(1+c))*(1-positiveFactor c r) := by
    unfold posA posB posQ
    field_simp [hr0.ne',hden.ne'] <;> ring
  have hA : 0 < posA B1 q1 c r := by
    rw [he]; exact add_pos_of_pos_of_nonneg (sub_pos.mpr hA1)
      (mul_nonneg (div_nonneg (mul_nonneg hc hq1.le) hden.le) (sub_nonneg.mpr hL))
  have hAB : posA B1 q1 c r < posB B1 q1 c r := by
    unfold posA; exact sub_lt_self _ (mul_pos hr0 hQ)
  exact ⟨hQ,hA,hAB⟩

/-- The actual nonnegative-c continuation in §5.1 has strictly negative
derivative of the combined energy-minus-eigenvalue-density. -/
theorem positive_exterior_derivative_neg {m c τ ω B1 q1 r : ℝ}
    (hr : 1 ≤ r) (hc0 : 0 ≤ c) (hc1 : c < m)
    (hτ : 0 < τ) (hω : 0 < ω) (hq1 : 0 < q1) (hA1 : q1 < B1) :
    deriv (fun r => density m c τ ω (posRho B1 q1 c r)
      (posA B1 q1 c r) (posB B1 q1 c r) (posQ q1 c r) (c*posQ q1 c r)) r < 0 := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hQ,hA,hAB⟩ := pos_state hr hc0 hq1 hA1
  have hB := hA.trans hAB
  have hρ : 0 < posRho B1 q1 c r := by unfold posRho; positivity
  obtain ⟨hB',hQ',hA',hρ'⟩ := pos_derivatives (B1 := B1) (q1 := q1) hr0 hc0
  let K := (m-c)*(3+c)
  have hK : 0 < K := mul_pos (sub_pos.mpr hc1) (by linarith)
  have hQ'0 : (-c-2)*posQ q1 c r/r < 0 := 
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hQ) hr0
  have hd := (((hQ'.pow 2).const_mul K).add
    (((hA'.pow 2).add ((hB'.pow 2).const_mul m)).const_mul τ)).sub
      ((hρ'.pow 2).const_mul ω)
  unfold density
  simp only [sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add]
  change deriv (fun x => reduced m K τ ω (posRho B1 q1 c x) (posA B1 q1 c x)
    (posB B1 q1 c x) (posQ q1 c x)) r < 0
  unfold reduced
  have hd0 : HasDerivAt
      (fun x => K*posQ q1 c x^2+τ*(posA B1 q1 c x^2+m*posB B1 q1 c x^2)-ω*posRho B1 q1 c x^2)
      (2*(K*posQ q1 c r*((-c-2)*posQ q1 c r/r)
        +τ*posQ q1 c r*(c*posA B1 q1 c r-m*posB B1 q1 c r)
        -ω*posRho B1 q1 c r*posA B1 q1 c r)) r := by
    convert hd using 1 <;> simp [Pi.pow_apply, Pi.add_apply, Pi.sub_apply] <;> ring
  rw [hd0.deriv]
  have ht : c * posA B1 q1 c r - m*posB B1 q1 c r < 0 := by
    have cx := mul_le_mul_of_nonneg_left hAB.le hc0
    have cy := mul_lt_mul_of_pos_right hc1 hB
    linarith only [cx,cy]
  have hten := mul_neg_of_pos_of_neg (mul_pos hτ hQ) ht
  have hben := mul_neg_of_pos_of_neg (mul_pos hK hQ) hQ'0
  have hmas := mul_pos (mul_pos hω hρ) hA
  linarith only [hten,hben,hmas]


/-- The positive-base real power used in the explicit auxetic continuation. -/
def posPow (a r : ℝ) : ℝ := Real.exp (a*Real.log r)
def auxIntegral (k r : ℝ) : ℝ :=
  if k=1 then Real.log r else (posPow (1-k) r-1)/(1-k)

def negAr (A1 k r : ℝ) : ℝ := A1*posPow (-k) r
def negRho (A1 q1 k r : ℝ) : ℝ := A1+q1+A1*auxIntegral k r
def negBr (A1 q1 k r : ℝ) : ℝ := negRho A1 q1 k r / r
def negQr (A1 q1 k r : ℝ) : ℝ := (negRho A1 q1 k r - r*negAr A1 k r)/r^2
def negPr (A1 k r : ℝ) : ℝ := -k*negAr A1 k r/r

private theorem posPow_shift {k r : ℝ} (hr : 0 < r) :
    posPow (1-k) r = r*posPow (-k) r := by
  unfold posPow
  rw [show (1-k)*Real.log r = Real.log r + (-k)*Real.log r by ring,
    Real.exp_add, Real.exp_log hr]

private theorem auxIntegral_identity (k r : ℝ) :
    posPow (1-k) r = 1+(1-k)*auxIntegral k r := by
  by_cases hk : k=1
  · subst k; simp [posPow]
  · have h : 1-k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
    simp only [auxIntegral, if_neg hk]
    field_simp [h] <;> ring

private theorem auxIntegral_nonneg {k r : ℝ} (hr : 1 ≤ r) :
    0 ≤ auxIntegral k r := by
  have hl := Real.log_nonneg hr
  by_cases hk : k=1
  · simp [auxIntegral,hk,hl]
  · simp only [auxIntegral, if_neg hk]
    by_cases hk' : k ≤ 1
    · apply div_nonneg _ (sub_nonneg.mpr hk')
      unfold posPow
      exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hk') hl))
    · exact div_nonneg_iff.mpr (Or.inr ⟨by
        unfold posPow
        exact sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (le_of_not_ge hk')) hl)),
        sub_nonpos.mpr (le_of_not_ge hk')⟩)

private theorem posPow_deriv {a r : ℝ} (hr : 0 < r) :
    HasDerivAt (posPow a) (a*posPow a r/r) r := by
  unfold posPow
  convert (((Real.hasDerivAt_log hr.ne').const_mul a).exp) using 1 <;> ring

private theorem auxIntegral_deriv {k r : ℝ} (hr : 0 < r) :
    HasDerivAt (auxIntegral k) (posPow (-k) r) r := by
  by_cases hk : k=1
  · subst k
    have hh : posPow (-1) r = r⁻¹ := by
      unfold posPow
      rw [neg_one_mul, Real.exp_neg, Real.exp_log hr]
    rw [hh]
    rw [show auxIntegral 1 = Real.log by funext x; simp [auxIntegral]]
    exact Real.hasDerivAt_log hr.ne'
  · have h : 1-k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
    rw [show auxIntegral k = (fun x => (posPow (1-k) x-1)/(1-k)) by
      funext x; simp [auxIntegral,hk]]
    have D := ((posPow_deriv (a := 1-k) hr).sub (hasDerivAt_const r (1:ℝ))).div_const (1-k)
    convert D using 1
    simp only [sub_zero]
    rw [posPow_shift hr]
    field_simp [hr.ne',h]

private theorem neg_derivatives {A1 q1 k r : ℝ} (hr : 0 < r) :
    HasDerivAt (negRho A1 q1 k) (negAr A1 k r) r ∧
    HasDerivAt (negAr A1 k) (negPr A1 k r) r ∧
    HasDerivAt (negBr A1 q1 k) (-negQr A1 q1 k r) r ∧
    HasDerivAt (negQr A1 q1 k)
      ((k*negAr A1 k r/r-2*negQr A1 q1 k r)/r) r ∧
    HasDerivAt (negPr A1 k) ((k+1)*(k*negAr A1 k r/r)/r) r := by
  have hρ : HasDerivAt (negRho A1 q1 k) (negAr A1 k r) r := by
    unfold negRho negAr
    convert (hasDerivAt_const r (A1+q1)).add ((auxIntegral_deriv (k:=k) hr).const_mul A1) using 1 <;> ring
  have hA : HasDerivAt (negAr A1 k) (negPr A1 k r) r := by
    unfold negAr negPr
    convert (posPow_deriv (a := -k) hr).const_mul A1 using 1 <;> simp [negAr] <;> ring
  have hB : HasDerivAt (negBr A1 q1 k) (-negQr A1 q1 k r) r := by
    have hD := hρ.div (hasDerivAt_id r) hr.ne'
    unfold negBr negQr
    convert hD using 1 <;> simp [id] <;> ring
  have hQ : HasDerivAt (negQr A1 q1 k)
      ((k*negAr A1 k r/r-2*negQr A1 q1 k r)/r) r := by
    have hD := (hρ.sub ((hasDerivAt_id r).mul hA)).div ((hasDerivAt_id r).pow 2)
      (pow_ne_zero _ hr.ne')
    unfold negQr
    convert hD using 1 <;> simp [id,negPr] <;> field_simp [hr.ne'] <;> ring
  have hp : HasDerivAt (negPr A1 k) ((k+1)*(k*negAr A1 k r/r)/r) r := by
    have hD := (hA.const_mul (-k)).div (hasDerivAt_id r) hr.ne'
    unfold negPr
    convert hD using 1 <;> simp [id, negPr] <;> field_simp [hr.ne'] <;> ring
  exact ⟨hρ,hA,hB,hQ,hp⟩

private theorem neg_state {A1 q1 k ν r : ℝ}
    (hr : 1 ≤ r) (hA1 : 0 < A1) (hq1 : 0 < q1) (hk : 0 < k) (hν : ν < 1)
    (hkrel : k*A1=ν*q1) :
    0 < negAr A1 k r ∧ 0 < negRho A1 q1 k r ∧
    0 < negQr A1 q1 k r ∧
    0 < k*negAr A1 k r/(r*negQr A1 q1 k r) ∧
    k*negAr A1 k r/(r*negQr A1 q1 k r) < 1 ∧
    negAr A1 k r + r*negQr A1 q1 k r = negBr A1 q1 k r := by
  have hr0 : 0 < r := by linarith
  have hH := auxIntegral_nonneg (k := k) hr
  have hA : 0 < negAr A1 k r := by unfold negAr posPow; positivity
  have hρ : 0 < negRho A1 q1 k r := by
    unfold negRho
    linarith only [hA1,hq1,mul_nonneg hA1.le hH]
  have hD : r*negAr A1 k r = A1*(1+(1-k)*auxIntegral k r) := by
    unfold negAr
    rw [← auxIntegral_identity, posPow_shift hr0]; ring
  have hC : negRho A1 q1 k r-r*negAr A1 k r = q1+A1*k*auxIntegral k r := by
    rw [hD]; unfold negRho; ring
  have hQ : 0 < negQr A1 q1 k r := by
    unfold negQr; rw [hC]; positivity
  have hy : 0 < k*negAr A1 k r/(r*negQr A1 q1 k r) := by positivity
  have hC' : negRho A1 q1 k r - r*negAr A1 k r - k*(r*negAr A1 k r)
      = (1-ν)*q1+A1*k^2*auxIntegral k r := by
    rw [hC,hD]
    calc
      q1+A1*k*auxIntegral k r-k*(A1*(1+(1-k)*auxIntegral k r))
        = q1-k*A1+A1*k^2*auxIntegral k r := by ring
      _ = _ := by rw [hkrel]; ring
  have hCpos : 0 < (1-ν)*q1+A1*k^2*auxIntegral k r := by
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hν) hq1) (by positivity)
  have hy1 : k*negAr A1 k r/(r*negQr A1 q1 k r) < 1 := by
    apply (div_lt_iff₀ (mul_pos hr0 hQ)).2
    have hC'' : 0 < negRho A1 q1 k r-r*negAr A1 k r-k*(r*negAr A1 k r) := by rw [hC']; exact hCpos
    have H := sub_pos.mp hC''
    have hrel : (r*negQr A1 q1 k r)*r=(negRho A1 q1 k r-r*negAr A1 k r) := by
      unfold negQr
      field_simp [hr0.ne'] <;> ring
    apply (mul_lt_mul_iff_right₀ hr0).mp
    calc
      r*(k*negAr A1 k r) = k*(r*negAr A1 k r) := by ring
      _ < negRho A1 q1 k r-r*negAr A1 k r := H
      _ = r*(1*(r*negQr A1 q1 k r)) := by rw [← hrel]; ring
  have hB : negAr A1 k r + r*negQr A1 q1 k r = negBr A1 q1 k r := by
    unfold negQr negBr; field_simp [hr0.ne'] <;> ring
  exact ⟨hA,hρ,hQ,hy,hy1,hB⟩

private theorem bending_sign {y ν k K : ℝ}
    (hy : 0<y) (hy1 : y<1) (hν : 0<ν) (hν1 : ν<1) (hk : 0≤k) (hK : 0<K) :
    (y-2)*((y-ν)^2+K)+(y-ν)*y*(1-k-y) ≤ -K+(1+k)/4 := by
  have hmain : (y-2)*((y-ν)^2+K) ≤ -K := by
    calc
      (y-2)*((y-ν)^2+K) ≤ (-1)*((y-ν)^2+K) := by gcongr <;> linarith
      _ ≤ -K := by linarith only [sq_nonneg (y-ν)]
  have hmax : y*(1-y) ≤ 1/4 := by nlinarith only [sq_nonneg (y-1/2)]
  have hcross : (y-ν)*y*(1-k-y) ≤ (1+k)/4 := by
    by_cases h : ν≤y
    · calc
        (y-ν)*y*(1-k-y) ≤ (y-ν)*y*(1-y) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sub_nonneg.mpr h) hy.le)
        _ = (y-ν)*(y*(1-y)) := by ring
        _ ≤ 1*(y*(1-y)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hy.le (sub_nonneg.mpr hy1.le))
        _ = y*(1-y) := by ring
        _ ≤ (1+k)/4 := by linarith only [hmax,hk]
    · have hyν : 0 ≤ ν-y := by linarith
      have hymax : (ν-y)*y ≤ 1/4 := by
        calc
          (ν-y)*y ≤ (1-y)*y := mul_le_mul_of_nonneg_right (by linarith) hy.le
          _ ≤ 1/4 := by linarith only [hmax]
      calc
        (y-ν)*y*(1-k-y) = (ν-y)*y*(k+y-1) := by ring
        _ ≤ (ν-y)*y*k := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ k*(1/4) := by nlinarith only [mul_le_mul_of_nonneg_right hymax hk]
        _ ≤ (1+k)/4 := by linarith
  linarith only [hmain,hcross]

/-- The explicit auxetic continuation in §5.2, including all 0<ν<1. The
boundary-moment consequence k≤(τ+s)/d is the displayed equation (15). -/
theorem negative_exterior_derivative_neg {m ν τ ω s A1 q1 k r : ℝ}
    (hr : 1 ≤ r) (hm : 1 ≤ m) (hν : 0 < ν) (hν1 : ν < 1)
    (hτ : 0 < τ) (hω : 0 < ω) (hsD : s < m+3)
    (hA1 : 0 < A1) (hq1 : 0 < q1) (hk : 0 < k)
    (hkrel : k*A1 = ν*q1) (hkcap : k ≤ (τ+s)/(m+1)) :
    deriv (fun r => density m (-ν) τ ω (negRho A1 q1 k r)
      (negAr A1 k r) (negBr A1 q1 k r) (negQr A1 q1 k r) (negPr A1 k r)) r < 0 := by
  have hr0 : 0<r := by linarith
  obtain ⟨hA,hρ,hQ,hy,hy1,hB⟩ := neg_state hr hA1 hq1 hk hν1 hkrel
  obtain ⟨hρ',hA',hB',hq',hp'⟩ := neg_derivatives (A1:=A1) (q1:=q1) (k:=k) hr0
  let K := (m + ν)*(3-ν)
  let Q := negQr A1 q1 k r
  let A := negAr A1 k r
  let B := negBr A1 q1 k r
  let ρ := negRho A1 q1 k r
  let p := negPr A1 k r
  let y := k*A/(r*Q)
  have hQ0 : 0 < Q := hQ
  have hAB : A+r*Q=B := hB
  have hK : 0<K := by dsimp [K]; exact mul_pos (by linarith) (by linarith)
  have hK2 : 2*m<K := by
    dsimp [K]
    nlinarith only [mul_pos (show 0<m+ν by linarith) (show 0<1-ν by linarith),hν]
  have hkl : k ≤ τ+2 := hkcap.trans ((div_le_iff₀ (by linarith : 0<m+1)).2 (by
    nlinarith only [hsD,hm,mul_nonneg hτ.le (show 0≤m by linarith)]))
  have hneg : -K+(1+k)/4-τ*m<0 := by
    nlinarith only [hK2,hkl,hm,hτ,mul_nonneg (show 0≤m-1 by linarith) hτ.le]
  have hpY : p = -y*Q := by
    change -k*A/r = -(k*A/(r*Q))*Q
    field_simp [hr0.ne',hQ0.ne'] <;> ring
  have hQd : (k*A/r-2*Q)/r = (y-2)*Q/r := by
    dsimp [y]; field_simp [hr0.ne',hQ0.ne'] <;> ring
  have hPd : (k+1)*(k*A/r)/r = (k+1)*y*Q/r := by
    dsimp [y]; field_simp [hr0.ne',hQ0.ne'] <;> ring
  have hbeq :
     (p+ν*Q)*((k+1)*(k*A/r)/r+ν*((k*A/r-2*Q)/r)) + K*Q*((k*A/r-2*Q)/r)
       = (Q^2/r)*((y-2)*((y-ν)^2+K)+(y-ν)*y*(1-k-y)) := by
    rw [hpY,hQd,hPd]; field_simp [hr0.ne'] <;> ring
  have hbend := mul_le_mul_of_nonneg_left
    (bending_sign (y:=y) (ν:=ν) (k:=k) (K:=K) hy hy1 hν hν1 hk.le hK)
    (by positivity : 0≤Q^2/r)
  rw [← hbeq] at hbend
  have hBq : Q^2/r ≤ B*Q := by
    have hA0 : 0 ≤ A := hA.le
    have hRq : Q/r ≤ B := by
      calc
        Q/r ≤ Q/1 := div_le_div_of_nonneg_left hQ0.le (by norm_num) hr
        _ = Q := div_one Q
        _ ≤ r*Q := by simpa using mul_le_mul_of_nonneg_right hr hQ0.le
        _ ≤ B := by rw [← hAB]; linarith only [hA0]
    calc
      Q^2/r = (Q/r)*Q := by ring
      _ ≤ B*Q := mul_le_mul_of_nonneg_right hRq hQ0.le
  have htent : τ*(A*p-m*B*Q) ≤ (Q^2/r)*(-τ*m) := by
    have hp0 : p<0 := by rw [hpY]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hy) hQ
    have hm0 : 0<m := by linarith
    have h1 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hτ hA).le hp0.le
    have h2 := mul_le_mul_of_nonneg_left hBq (mul_pos hτ hm0).le
    nlinarith only [h1,h2]
  have hmass : 0<ω*ρ*A := mul_pos (mul_pos hω hρ) hA
  have hfin := mul_neg_of_pos_of_neg (show 0<Q^2/r by positivity) hneg
  have hf :
     (p+ν*Q)*((k+1)*(k*A/r)/r+ν*((k*A/r-2*Q)/r)) + K*Q*((k*A/r-2*Q)/r)
        + τ*(A*p-m*B*Q)-ω*ρ*A<0 := by
    nlinarith only [hbend,htent,hmass,hfin]
  have hfull := (((hp'.add (hq'.const_mul ν)).pow 2).add
      (((hq'.pow 2).const_mul K).add
          (((hA'.pow 2).add ((hB'.pow 2).const_mul m)).const_mul τ))).sub
      ((hρ'.pow 2).const_mul ω)
  have hfull0 : HasDerivAt (fun x => density m (-ν) τ ω (negRho A1 q1 k x)
      (negAr A1 k x) (negBr A1 q1 k x) (negQr A1 q1 k x) (negPr A1 k x))
    (2*((p+ν*Q)*((k+1)*(k*A/r)/r+ν*((k*A/r-2*Q)/r)) + K*Q*((k*A/r-2*Q)/r)
        + τ*(A*p-m*B*Q)-ω*ρ*A)) r := by
    convert hfull using 1 <;>
      first
      | funext x
        simp [density,reduced,K,Pi.pow_apply,Pi.add_apply,Pi.sub_apply, sub_eq_add_neg] <;> ring
      | simp [p,y,Q,K,A,B,ρ,Pi.pow_apply,Pi.add_apply,Pi.sub_apply] <;> ring
  rw [hfull0.deriv]; linarith only [hf]


/-- Equal-volume comparison, with the strict conclusion whenever either
difference set has positive measure. This is the signed density argument
in §6, not rearrangement of the energy and mass independently. -/
theorem equal_volume_density_comparison {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {Ω ball : Set X} {F : X → ℝ} {c : ℝ}
    (hΩ : MeasurableSet Ω) (hb : MeasurableSet ball)
    (hfin : μ Ω ≠ ⊤) (hbfin : μ ball ≠ ⊤) (hvol : μ Ω = μ ball)
    (hiΩ : IntegrableOn F Ω μ) (hib : IntegrableOn F ball μ)
    (hin : ∀ᵐ x ∂μ.restrict ball, c < F x)
    (hout : ∀ᵐ x ∂μ.restrict (Ω \ ball), F x < c) :
    (∫ x in Ω, F x ∂μ) ≤ ∫ x in ball, F x ∂μ ∧
      ((μ (Ω \ ball) ≠ 0 ∨ μ (ball \ Ω) ≠ 0) →
        (∫ x in Ω, F x ∂μ) < ∫ x in ball, F x ∂μ) := by
  have hfi₁ : IntegrableOn (fun x => c - F x) (Ω \ ball) μ :=
    let hC : IntegrableOn (fun _ : X => c) (Ω \ ball) μ :=
      integrableOn_const (measure_ne_top_of_subset diff_subset hfin)
    hC.sub (hiΩ.mono_set diff_subset)
  have hfi₂ : IntegrableOn (fun x => F x - c) (ball \ Ω) μ :=
    (hib.mono_set diff_subset).sub (integrableOn_const (measure_ne_top_of_subset diff_subset hbfin))
  have hin' : ∀ᵐ x ∂μ.restrict (ball \ Ω), c < F x :=
    ae_mono (Measure.restrict_mono diff_subset le_rfl) hin
  have hnon₁ : 0 ≤ᵐ[μ.restrict (Ω \ ball)] (fun x => c-F x) :=
    hout.mono (fun _ hx => sub_nonneg.mpr hx.le)
  have hnon₂ : 0 ≤ᵐ[μ.restrict (ball \ Ω)] (fun x => F x-c) :=
    hin'.mono (fun _ hx => sub_nonneg.mpr hx.le)
  have hvol' : μ.real (Ω \ ball) = μ.real (ball \ Ω) := by
    have h₁ := measureReal_inter_add_diff (μ := μ) (s := Ω) hb hfin
    have h₂ := measureReal_inter_add_diff (μ := μ) (s := ball) hΩ hbfin
    have h' : μ.real Ω = μ.real ball := congrArg ENNReal.toReal hvol
    rw [inter_comm ball Ω] at h₂
    linarith only [h₁,h₂,h']
  have haux₁ := integral_inter_add_diff hb hiΩ
  have haux₂ := integral_inter_add_diff hΩ hib
  rw [inter_comm ball Ω] at haux₂
  have hconst₁ : IntegrableOn (fun _ : X => c) (Ω \ ball) μ :=
    integrableOn_const (measure_ne_top_of_subset diff_subset hfin)
  have hconst₂ : IntegrableOn (fun _ : X => c) (ball \ Ω) μ :=
    integrableOn_const (measure_ne_top_of_subset diff_subset hbfin)
  have heq₁ : (∫ x in Ω \ ball, c-F x ∂μ) = μ.real (Ω \ ball)*c - ∫ x in Ω \ ball, F x ∂μ := by
    rw [integral_sub hconst₁ (hiΩ.mono_set diff_subset), setIntegral_const, smul_eq_mul]
  have heq₂ : (∫ x in ball \ Ω, F x-c ∂μ) = (∫ x in ball \ Ω, F x ∂μ) - μ.real (ball \ Ω)*c := by
    rw [integral_sub (hib.mono_set diff_subset) hconst₂, setIntegral_const, smul_eq_mul]
  have hnn₁ := integral_nonneg_of_ae hnon₁
  have hnn₂ := integral_nonneg_of_ae hnon₂
  rw [heq₁,hvol'] at hnn₁
  rw [heq₂] at hnn₂
  constructor
  · linarith only [haux₁,haux₂,hnn₁,hnn₂]
  · intro hnon
    rcases hnon with hs|hs
    · have hpos : 0 < ∫ x in Ω \ ball, c-F x ∂μ := by
        apply (integral_pos_iff_support_of_nonneg_ae hnon₁ hfi₁).2
        have hmem : ∀ᵐ x ∂μ.restrict (Ω \ ball), x ∈ Function.support (fun x => c-F x) :=
          hout.mono (fun _ hx => (sub_pos.mpr hx).ne')
        have huv : (μ.restrict (Ω \ ball)) (Function.support (fun x => c-F x)) =
          (μ.restrict (Ω \ ball)) Set.univ := measure_congr (hmem.mono fun _ hx => propext (Iff.intro (fun _ => trivial) (fun _ => hx)))
        rw [huv,Measure.restrict_apply_univ]
        exact pos_iff_ne_zero.mpr hs
      rw [heq₁,hvol'] at hpos
      linarith only [haux₁,haux₂,hpos,hnn₂]
    · have hpos : 0 < ∫ x in ball \ Ω, F x-c ∂μ := by
        apply (integral_pos_iff_support_of_nonneg_ae hnon₂ hfi₂).2
        have hmem : ∀ᵐ x ∂μ.restrict (ball \ Ω), x ∈ Function.support (fun x => F x-c) :=
          hin'.mono (fun _ hx => (sub_pos.mpr hx).ne')
        have huv : (μ.restrict (ball \ Ω)) (Function.support (fun x => F x-c)) =
          (μ.restrict (ball \ Ω)) Set.univ := measure_congr (hmem.mono fun _ hx => propext (Iff.intro (fun _ => trivial) (fun _ => hx)))
        rw [huv,Measure.restrict_apply_univ]
        exact pos_iff_ne_zero.mpr hs
      rw [heq₂] at hpos
      linarith only [haux₁,haux₂,hnn₁,hpos]

/-- The exact output of the variational comparison in §6. The Rayleigh
interface is the tested quotient inequality and zero ball energy of (6),
not a spectral-isoperimetric assumption. -/
theorem rayleigh_output_of_density {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {Ω ball : Set X} {F : X → ℝ} {c a b mass : ℝ}
    (hΩ : MeasurableSet Ω) (hb : MeasurableSet ball)
    (hfin : μ Ω ≠ ⊤) (hbfin : μ ball ≠ ⊤) (hvol : μ Ω = μ ball)
    (hiΩ : IntegrableOn F Ω μ) (hib : IntegrableOn F ball μ)
    (hin : ∀ᵐ x ∂μ.restrict ball, c < F x)
    (hout : ∀ᵐ x ∂μ.restrict (Ω \ ball), F x < c)
    (hRayleigh : (a-b)*mass ≤ ∫ x in Ω, F x ∂μ) (hmass : 0<mass)
    (hBall : (∫ x in ball, F x ∂μ)=0) :
    a ≤ b ∧ ((μ (Ω \ ball) ≠ 0 ∨ μ (ball \ Ω) ≠ 0) → a<b) := by
  obtain ⟨h,hs⟩ := equal_volume_density_comparison μ hΩ hb hfin hbfin hvol hiΩ hib hin hout
  rw [hBall] at h
  constructor
  · have hmul := hRayleigh.trans h
    by_contra! hbad
    exact (not_lt_of_ge hmul) (mul_pos (sub_pos.mpr hbad) hmass)
  · intro hh
    have hstrict := hRayleigh.trans_lt (hs hh)
    rw [hBall] at hstrict
    by_contra! hbad
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hbad) hmass.le)) hstrict


/-- Verified matching value of the explicitly constructed §5.1 branch. -/
theorem positive_exterior_matching {m c τ ω B1 q1 : ℝ} :
    density m c τ ω (posRho B1 q1 c 1) (posA B1 q1 c 1) (posB B1 q1 c 1)
      (posQ q1 c 1) (c*posQ q1 c 1)
    = reduced m ((m-c)*(3+c)) τ ω B1 (B1-q1) B1 q1 := by
  simp [density,posRho,posA,posB,posQ,positiveFactor]

/-- Verified matching value of the explicitly constructed §5.2 branch. -/
theorem negative_exterior_matching {m ν τ ω A1 q1 k : ℝ} (hkrel : k*A1=ν*q1) :
    density m (-ν) τ ω (negRho A1 q1 k 1) (negAr A1 k 1) (negBr A1 q1 k 1)
      (negQr A1 q1 k 1) (negPr A1 k 1)
    = reduced m ((m+ν)*(3-ν)) τ ω (A1+q1) A1 (A1+q1) q1 := by
  have h0 : auxIntegral k 1 = 0 := by by_cases hk:k=1 <;> simp [auxIntegral,posPow,hk]
  simp [density,negRho,negAr,negBr,negQr,negPr,posPow,h0, neg_mul, hkrel, sub_eq_add_neg]

/-- Strict outside ordering across the full nonnegative-c diameter. -/
theorem positive_exterior_density_lt {m c τ ω B1 q1 r : ℝ}
    (hr : 1 < r) (hc0 : 0 ≤ c) (hc1 : c < m)
    (hτ : 0 < τ) (hω : 0 < ω) (hq1 : 0 < q1) (hA1 : q1 < B1) :
    density m c τ ω (posRho B1 q1 c r) (posA B1 q1 c r) (posB B1 q1 c r)
      (posQ q1 c r) (c*posQ q1 c r)
      < reduced m ((m-c)*(3+c)) τ ω B1 (B1-q1) B1 q1 := by
  let F := fun x => density m c τ ω (posRho B1 q1 c x) (posA B1 q1 c x)
    (posB B1 q1 c x) (posQ q1 c x) (c*posQ q1 c x)
  have hD : ∀ x ∈ Ici (1:ℝ), deriv F x<0 := fun x hx =>
    positive_exterior_derivative_neg hx hc0 hc1 hτ hω hq1 hA1
  have hc : ContinuousOn F (Ici (1:ℝ)) := fun x hx =>
    ((differentiableAt_of_deriv_ne_zero (ne_of_lt (hD x hx))).continuousAt).continuousWithinAt
  have hM : StrictAntiOn F (Ici (1:ℝ)) := strictAntiOn_of_deriv_neg (convex_Ici 1) hc
    (fun x hx => hD x (interior_subset hx))
  exact (hM (by simp : (1:ℝ) ∈ Ici 1) (by exact hr.le) hr).trans_le
    (le_of_eq positive_exterior_matching)

/-- Strict outside ordering, also in the full auxetic range −1<c<0. -/
theorem negative_exterior_density_lt {m ν τ ω s A1 q1 k r : ℝ}
    (hr : 1 < r) (hm : 1 ≤ m) (hν : 0 < ν) (hν1 : ν < 1)
    (hτ : 0 < τ) (hω : 0 < ω) (hsD : s < m+3)
    (hA1 : 0 < A1) (hq1 : 0 < q1) (hk : 0 < k)
    (hkrel : k*A1 = ν*q1) (hkcap : k ≤ (τ+s)/(m+1)) :
    density m (-ν) τ ω (negRho A1 q1 k r) (negAr A1 k r)
        (negBr A1 q1 k r) (negQr A1 q1 k r) (negPr A1 k r)
      < reduced m ((m+ν)*(3-ν)) τ ω (A1+q1) A1 (A1+q1) q1 := by
  let F := fun x => density m (-ν) τ ω (negRho A1 q1 k x) (negAr A1 k x)
    (negBr A1 q1 k x) (negQr A1 q1 k x) (negPr A1 k x)
  have hD : ∀ x ∈ Ici (1:ℝ), deriv F x<0 := fun x hx =>
    negative_exterior_derivative_neg hx hm hν hν1 hτ hω hsD hA1 hq1 hk hkrel hkcap
  have hc : ContinuousOn F (Ici (1:ℝ)) := fun x hx =>
    ((differentiableAt_of_deriv_ne_zero (ne_of_lt (hD x hx))).continuousAt).continuousWithinAt
  have hM : StrictAntiOn F (Ici (1:ℝ)) := strictAntiOn_of_deriv_neg (convex_Ici 1) hc
    (fun x hx => hD x (interior_subset hx))
  exact (hM (by simp : (1:ℝ) ∈ Ici 1) (by exact hr.le) hr).trans_le
    (le_of_eq (negative_exterior_matching hkrel))

/-- Full strict interior comparison in §4; the boundary data is the
normal moment condition p(1)=c q(1). -/
theorem interior_density_gt_boundary
    {r s m c τ ω : ℝ} {ρ A B q p qdot : ℝ → ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hm : 1 ≤ m)
    (hc0 : -1 < c) (hc1 : c < m)
    (hs : 0 < s) (hsD : s < m+3)
    (hτ0 : 0 < τ) (hτ : s/(m+3-s) ≤ τ/s) (hω : ω=s*(s+τ))
    (hbd : p 1 = c*q 1)
    (ha : ∀ t ∈ Ioc (0:ℝ) 1, HasDerivAt ρ (A t) t ∧
      HasDerivAt A (p t) t ∧ HasDerivAt B (-q t) t ∧ HasDerivAt q (qdot t) t ∧
      ρ t=t*B t ∧ 0 < A t ∧ 0 < B t ∧ 0 < q t ∧ A t=B t-t*q t ∧
      p t<m*q t ∧ qdot t= -(p t+2*q t)/t ∧ qdot t≤q t/t ∧
      t*q t/B t≤(s*t^2/(m+3))/(1-(s*t^2/(m+3))/2)) :
    density m c τ ω (ρ 1) (A 1) (B 1) (q 1) (p 1) <
      density m c τ ω (ρ r) (A r) (B r) (q r) (p r) := by
  let G := fun t => reduced m ((m-c)*(3+c)) τ ω (ρ t) (A t) (B t) (q t)
  have hD : ∀ t ∈ Ioc (0:ℝ) 1, deriv G t<0 := by
    intro t ht
    obtain ⟨hd1,hd2,hd3,hd4,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := ha t ht
    exact interior_density_derivative_neg ht.1 ht.2 hm hc0 hc1 hs hsD hτ0 hτ hω
      hd1 hd2 hd3 hd4 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hC : ContinuousOn G (Ioc (0:ℝ) 1) := fun t ht =>
    ((differentiableAt_of_deriv_ne_zero (ne_of_lt (hD t ht))).continuousAt).continuousWithinAt
  have hG : StrictAntiOn G (Ioc (0:ℝ) 1) :=
    strictAntiOn_of_deriv_neg (convex_Ioc 0 1) hC (fun t ht => hD t (interior_subset ht))
  have h := hG (show r ∈ Ioc (0:ℝ) 1 from ⟨hr,hr1.le⟩)
    (show (1:ℝ) ∈ Ioc (0:ℝ) 1 by norm_num) hr1
  unfold density
  rw [hbd,sub_self,zero_pow (by norm_num : (2:ℕ)≠0),zero_add]
  exact lt_of_lt_of_le h (le_add_of_nonneg_left (sq_nonneg _))

end
end ChasmanFreePlate

#print axioms ChasmanFreePlate.interior_density_derivative_neg
#print axioms ChasmanFreePlate.interior_density_gt_boundary
#print axioms ChasmanFreePlate.positive_exterior_density_lt
#print axioms ChasmanFreePlate.negative_exterior_density_lt
#print axioms ChasmanFreePlate.equal_volume_density_comparison
#print axioms ChasmanFreePlate.rayleigh_output_of_density
