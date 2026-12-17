import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Real.Basic

namespace ChenDokovic
open Polynomial

theorem splitLowest {R : Type*} [Semiring R] (p : Polynomial R) (hp : p ≠ 0) :
    ∃ q : Polynomial R, p = X ^ p.natTrailingDegree * q ∧
      q.coeff 0 = p.trailingCoeff ∧ q.coeff 0 ≠ 0 := by
  have hd : X ^ p.natTrailingDegree ∣ p :=
    X_pow_dvd_iff.mpr fun d h => coeff_eq_zero_of_lt_natTrailingDegree h
  obtain ⟨q, hq⟩ := hd
  have hcoeff : q.coeff 0 = p.trailingCoeff := by
    unfold trailingCoeff
    have he := congrArg (fun r : Polynomial R => r.coeff (0 + p.natTrailingDegree)) hq
    change p.coeff (0 + p.natTrailingDegree) = (X ^ p.natTrailingDegree * q).coeff (0 + p.natTrailingDegree) at he
    rw [coeff_X_pow_mul] at he
    simpa only [zero_add] using he.symm
  exact ⟨q, hq, hcoeff, fun h => hp (trailingCoeff_eq_zero.mp (hcoeff.symm.trans h))⟩

/-- Successive extraction in the order eta, epsilon, s. The final coefficient
is a nonzero real polynomial in the outer parameter t. -/
theorem extractThree (P : Polynomial (Polynomial (Polynomial (Polynomial ℝ))))
    (hP : P ≠ 0) :
    ∃ U : Polynomial (Polynomial (Polynomial (Polynomial ℝ))),
    ∃ V : Polynomial (Polynomial (Polynomial ℝ)),
    ∃ W : Polynomial (Polynomial ℝ),
    ∃ A : Polynomial ℝ,
      P = X ^ P.natTrailingDegree * U ∧
      U.coeff 0 = X ^ (U.coeff 0).natTrailingDegree * V ∧
      V.coeff 0 = X ^ (V.coeff 0).natTrailingDegree * W ∧
      W.coeff 0 = A ∧ A ≠ 0 := by
  obtain ⟨U, hU, _, hU0⟩ := splitLowest P hP
  obtain ⟨V, hV, _, hV0⟩ := splitLowest (U.coeff 0) hU0
  obtain ⟨W, hW, _, hW0⟩ := splitLowest (V.coeff 0) hV0
  exact ⟨U,V,W,W.coeff 0,hU,hV,hW,rfl,hW0⟩

#print axioms splitLowest
#print axioms extractThree
end ChenDokovic

namespace ChenDokovic
open Polynomial Filter
open scoped Topology

/-- The nonzero constant coefficient of the quotient fixes its sign in
a two-sided real neighborhood. No positive-only specialization is assumed. -/
theorem signOfQuotient (q : Polynomial ℝ) (h : q.coeff 0 ≠ 0) :
    ∀ᶠ x in 𝓝 0, 0 < q.eval x * q.coeff 0 := by
  have h0 : q.eval 0 = q.coeff 0 := by simp [coeff_zero_eq_eval_zero]
  rcases lt_or_gt_of_ne h with hn | hp
  · have hc : ∀ᶠ x in 𝓝 (0 : ℝ), q.eval x < 0 :=
      q.continuous.continuousAt.eventually_lt continuousAt_const (h0 ▸ hn)
    filter_upwards [hc] with x hx using mul_pos_of_neg_of_neg hx hn
  · have hc : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < q.eval x :=
      continuousAt_const.eventually_lt q.continuous.continuousAt (h0 ▸ hp)
    filter_upwards [hc] with x hx using mul_pos hx hp

/-- A lowest nonzero term controls the real sign, for either sign of x
and including all nonzero x in a sufficiently small neighborhood. -/
theorem lowestRealSign (p : Polynomial ℝ) (hp : p ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), x ≠ 0 →
      0 < p.eval x * (x ^ p.natTrailingDegree * p.trailingCoeff) := by
  obtain ⟨q, hpq, hq, hqn⟩ := splitLowest p hp
  filter_upwards [signOfQuotient q hqn] with x hprod hx
  have he : p.eval x = x ^ p.natTrailingDegree * q.eval x := by
    conv_lhs => rw [hpq]
    simp
  rw [he, ← hq]
  calc
    0 < (x ^ p.natTrailingDegree)^2 * (q.eval x * q.coeff 0) :=
      mul_pos (sq_pos_of_ne_zero (pow_ne_zero _ hx)) hprod
    _ = (x ^ p.natTrailingDegree * q.eval x) *
        (x ^ p.natTrailingDegree * q.coeff 0) := by ring

#print axioms signOfQuotient
#print axioms lowestRealSign
end ChenDokovic

namespace ChenDokovic
open Polynomial Filter
open scoped Topology

abbrev OuterPoly := Polynomial ℝ
abbrev SPoly := Polynomial OuterPoly
abbrev EPoly := Polynomial SPoly
abbrev EtaPoly := Polynomial EPoly

noncomputable def evalT (t : ℝ) : OuterPoly →+* ℝ := evalRingHom t
noncomputable def evalS (t s : ℝ) : SPoly →+* ℝ := eval₂RingHom (evalT t) s
noncomputable def evalE (t s e : ℝ) : EPoly →+* ℝ := eval₂RingHom (evalS t s) e
noncomputable def evalEta (t s e n : ℝ) : EtaPoly →+* ℝ := eval₂RingHom (evalE t s e) n

private theorem sameSignTrans {a b c : ℝ} (hab : 0 < a*b) (hbc : 0 < b*c) :
    0 < a*c := by
  rcases (mul_pos_iff.mp hab) with h|h
  · exact mul_pos h.1 ((mul_pos_iff.mp hbc).resolve_right
      (fun k => (not_lt_of_ge h.2.le) k.1)).2
  · exact mul_pos_of_neg_of_neg h.1 ((mul_pos_iff.mp hbc).resolve_left
      (fun k => (not_lt_of_ge h.2.le) k.1)).2

private theorem positiveProduct_right_ne_zero {a b : ℝ} (h : 0 < a*b) : b ≠ 0 := by
  intro hb
  simp [hb] at h

private theorem positiveProduct_left_ne_zero {a b : ℝ} (h : 0 < a*b) : a ≠ 0 := by
  intro ha
  simp [ha] at h

/-- Exact order from the paper: t first, then nonzero s, then positive epsilon,
then positive eta. The neighborhoods may depend on all previously fixed choices. -/
theorem orderedThreeSign (P : EtaPoly) (hP : P ≠ 0) :
    ∃ (c : ℕ) (A : OuterPoly), A ≠ 0 ∧
      ∀ t : ℝ, A.eval t ≠ 0 →
        ∀ᶠ s : ℝ in 𝓝 0, s ≠ 0 →
          ∀ᶠ e : ℝ in 𝓝 0, 0 < e →
            ∀ᶠ n : ℝ in 𝓝 0, 0 < n →
              0 < evalEta t s e n P * (s ^ c * A.eval t) := by
  obtain ⟨U,V,W,A,hPfact,hUfact,hVfact,hWconst,hA⟩ := extractThree P hP
  refine ⟨(V.coeff 0).natTrailingDegree,A,hA,?_⟩
  intro t ht
  have hcw : (W.map (evalT t)).coeff 0 = A.eval t := by
    simp [coeff_map,hWconst,evalT]
  have hS := signOfQuotient (W.map (evalT t)) (hcw ▸ ht)
  filter_upwards [hS] with s hS hs
  simp only [hcw,eval_map] at hS
  have hv : evalS t s (V.coeff 0) =
      s ^ (V.coeff 0).natTrailingDegree * evalS t s W := by
    conv_lhs => rw [hVfact]
    simp [evalS]
  have hVsign : 0 < evalS t s (V.coeff 0) * (s ^ (V.coeff 0).natTrailingDegree * A.eval t) := by
    rw [hv]
    exact (show 0 < (s ^ (V.coeff 0).natTrailingDegree)^2 *
      (evalS t s W * A.eval t) from
        mul_pos (sq_pos_of_ne_zero (pow_ne_zero _ hs)) hS).trans_eq (by ring)
  have hcv : (V.map (evalS t s)).coeff 0 = evalS t s (V.coeff 0) := coeff_map _ _
  have hE := signOfQuotient (V.map (evalS t s))
    (hcv ▸ positiveProduct_left_ne_zero hVsign)
  filter_upwards [hE] with e hE he
  simp only [hcv,eval_map] at hE
  have hu : evalE t s e (U.coeff 0) =
      e ^ (U.coeff 0).natTrailingDegree * evalE t s e V := by
    conv_lhs => rw [hUfact]
    simp [evalE]
  have hUsign : 0 < evalE t s e (U.coeff 0) * (s ^ (V.coeff 0).natTrailingDegree * A.eval t) := by
    rw [hu,mul_assoc]
    exact mul_pos (pow_pos he _) (sameSignTrans hE hVsign)
  have hcu : (U.map (evalE t s e)).coeff 0 = evalE t s e (U.coeff 0) := coeff_map _ _
  have hN := signOfQuotient (U.map (evalE t s e))
    (hcu ▸ positiveProduct_left_ne_zero hUsign)
  filter_upwards [hN] with n hN hn
  simp only [hcu,eval_map] at hN
  have hnp : evalEta t s e n P = n ^ P.natTrailingDegree * evalEta t s e n U := by
    conv_lhs => rw [hPfact]
    simp [evalEta]
  rw [hnp,mul_assoc]
  exact mul_pos (pow_pos hn _) (sameSignTrans hN hUsign)

#print axioms orderedThreeSign
end ChenDokovic
