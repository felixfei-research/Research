import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Support

open MeasureTheory

open scoped BigOperators

namespace CoulombLevyLieb

/-- Before recentering, `d` is the active-coordinate displacement from the
center of a diagonal quadratic form. Moving a Euclidean distance `R` towards
that center decreases the half-quadratic energy by at least `τ R² / 2`,
provided the center is at distance at least `R` and every active eigenvalue
is at least `τ`. This is the remote-center branch of the local lower bound. -/
theorem remoteCenter_step {n : ℕ} (weight d : Fin n → ℝ) (τ R : ℝ)
    (hτ : 0 ≤ τ) (hR : 0 < R) (hweight : ∀ i, τ ≤ weight i)
    (hfar : R ≤ Real.sqrt (∑ i, (d i)^2)) :
    let D := Real.sqrt (∑ i, (d i)^2)
    let s := R / D
    τ * R^2 / 2 ≤
      ((∑ i, weight i * (d i)^2) - (∑ i, weight i * ((1 - s) * d i)^2)) / 2 := by
  classical
  let S : ℝ := ∑ i, (d i)^2
  let D : ℝ := Real.sqrt S
  let s : ℝ := R / D
  let A : ℝ := ∑ i, weight i * (d i)^2
  change R ≤ D at hfar
  change τ * R^2 / 2 ≤ (A - ∑ i, weight i * ((1 - s) * d i)^2) / 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg (d i))
  have hDpos : 0 < D := lt_of_lt_of_le hR hfar
  have hDsq : D^2 = S := Real.sq_sqrt hS
  have hsnon : 0 ≤ s := div_nonneg hR.le hDpos.le
  have hsle : s ≤ 1 := (div_le_one hDpos).2 hfar
  have hsD : s * D = R := div_mul_cancel₀ R hDpos.ne'
  have hA : τ * S ≤ A := by
    unfold S A
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (hweight i) (sq_nonneg (d i)))
  have hAnon : 0 ≤ A := (mul_nonneg hτ hS).trans hA
  have hc : s ≤ 1 - (1 - s)^2 := by
    nlinarith [mul_nonneg hsnon (sub_nonneg.mpr hsle)]
  have hrecenter : (∑ i, weight i * ((1 - s) * d i)^2) = (1 - s)^2 * A := by
    unfold A
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hrecenter]
  have hbound : τ * R^2 ≤ A - (1 - s)^2 * A := calc
    τ * R^2 ≤ τ * (R * D) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfar hR.le) hτ
    _ = s * (τ * S) := by
      rw [← hDsq]
      calc
        τ * (R * D) = τ * ((s * D) * D) := congrArg (fun x : ℝ => τ * (x * D)) hsD.symm
        _ = s * (τ * D^2) := by ring
    _ ≤ s * A := mul_le_mul_of_nonneg_left hA hsnon
    _ ≤ (1 - (1 - s)^2) * A := mul_le_mul_of_nonneg_right hc hAnon
    _ = A - (1 - s)^2 * A := by ring
  linarith

#print axioms remoteCenter_step

/-- The real one-dimensional oscillator lower bound on an interval with zero
endpoint values. Applying it to a real smooth compactly supported fiber on
an interval containing its support yields the same bound on the real line. -/
theorem real_oscillator_interval (f : ℝ → ℝ) {a b ω : ℝ}
    (hf : ContDiff ℝ 1 f) (hab : a ≤ b) (hfa : f a = 0) (hfb : f b = 0) :
    ω / 2 * (∫ x in a..b, f x^2) ≤
      (∫ x in a..b, (deriv f x)^2 + ω^2 * x^2 * (f x)^2) / 2 := by
  let P : ℝ → ℝ := fun x => f x ^ 2
  let B : ℝ → ℝ := fun x => 2 * x * f x * deriv f x
  let F : ℝ → ℝ := fun x => x * f x ^ 2
  let E : ℝ → ℝ := fun x => (deriv f x)^2 + ω^2 * x^2 * (f x)^2
  have hP : Continuous P := hf.continuous.pow 2
  have hB : Continuous B :=
    ((continuous_const.mul continuous_id).mul hf.continuous).mul hf.continuous_deriv_one
  have hE : Continuous E :=
    (hf.continuous_deriv_one.pow 2).add
      ((continuous_const.mul (continuous_id.pow 2)).mul (hf.continuous.pow 2))
  have hder (x : ℝ) : HasDerivAt F (P x + B x) x := by
    have h := (hasDerivAt_id x).mul (((hf.differentiable le_rfl x).hasDerivAt).pow 2)
    convert h using 1
    simp only [P, B, id_eq, one_mul, Pi.pow_apply]
    ring
  have hzero : (∫ x in a..b, P x + B x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hder x) ((hP.add hB).intervalIntegrable a b)]
    simp [F, hfa, hfb]
  have hcross : (∫ x in a..b, B x) = -(∫ x in a..b, P x) := by
    rw [intervalIntegral.integral_add (hP.intervalIntegrable a b)
      (hB.intervalIntegrable a b)] at hzero
    linarith
  have hsq : 0 ≤ ∫ x in a..b, (deriv f x + ω * x * f x)^2 :=
    intervalIntegral.integral_nonneg_of_forall hab (fun x => sq_nonneg _)
  have hexpand : (∫ x in a..b, (deriv f x + ω * x * f x)^2) =
      (∫ x in a..b, E x) + ω * (∫ x in a..b, B x) := by
    calc
      _ = (∫ x in a..b, E x + ω * B x) := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [E, B]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hE.intervalIntegrable a b)
          ((continuous_const.mul hB).intervalIntegrable a b)]
        rw [intervalIntegral.integral_const_mul]
  rw [hexpand, hcross] at hsq
  change ω / 2 * (∫ x in a..b, P x) ≤ (∫ x in a..b, E x) / 2
  nlinarith

#print axioms real_oscillator_interval

/-- The sharp real-scalar lower bound used on smooth, compactly supported
one-dimensional fibers in the local oscillator argument. This statement
does not formalize the complex or spin-valued extension or the IMS limit. -/
theorem real_oscillator_compact (f : ℝ → ℝ) (ω : ℝ)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ω / 2 * (∫ x, f x^2) ≤
      (∫ x, (deriv f x)^2 + ω^2 * x^2 * (f x)^2) / 2 := by
  change IsCompact (tsupport f) at hc
  obtain ⟨lo, hlo⟩ := hc.bddBelow
  obtain ⟨hi, hhi⟩ := hc.bddAbove
  let a := lo - 1
  let b := max lo hi + 1
  have hfsub : Function.support f ⊆ tsupport f := subset_tsupport f
  have hdfsub : Function.support (deriv f) ⊆ tsupport f := support_deriv_subset
  have hab : a ≤ b := by
    dsimp [a,b]
    linarith [le_max_left lo hi]
  have ht : tsupport f ⊆ Set.Ioo a b := by
    intro x hx
    have hlx := hlo hx
    have hxh := hhi hx
    change lo ≤ x at hlx
    change x ≤ hi at hxh
    exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith [le_max_right lo hi]⟩
  have hz {x : ℝ} (hx : x ∉ tsupport f) : f x = 0 := by
    by_contra h
    exact hx (hfsub h)
  have hdz {x : ℝ} (hx : x ∉ tsupport f) : deriv f x = 0 := by
    by_contra h
    exact hx (hdfsub h)
  have hfa : f a = 0 := hz (fun ha => (lt_irrefl a) (ht ha).1)
  have hfb : f b = 0 := hz (fun hb => (lt_irrefl b) (ht hb).2)
  let P : ℝ → ℝ := fun x => f x^2
  let E : ℝ → ℝ := fun x => (deriv f x)^2 + ω^2 * x^2 * (f x)^2
  have hP : Function.support P ⊆ Set.Ioc a b := by
    intro x hx
    by_contra h
    have hn : x ∉ tsupport f := fun hh => h ⟨(ht hh).1, (ht hh).2.le⟩
    exact hx (by simp [P, hz hn])
  have hE : Function.support E ⊆ Set.Ioc a b := by
    intro x hx
    by_contra h
    have hn : x ∉ tsupport f := fun hh => h ⟨(ht hh).1, (ht hh).2.le⟩
    exact hx (by simp [E, hz hn, hdz hn])
  have h := real_oscillator_interval (a := a) (b := b) (ω := ω) f hf hab hfa hfb
  change ω / 2 * (∫ x in a..b, P x) ≤ (∫ x in a..b, E x) / 2 at h
  rw [intervalIntegral.integral_eq_integral_of_support_subset hP,
      intervalIntegral.integral_eq_integral_of_support_subset hE] at h
  exact h

#print axioms real_oscillator_compact

end CoulombLevyLieb
