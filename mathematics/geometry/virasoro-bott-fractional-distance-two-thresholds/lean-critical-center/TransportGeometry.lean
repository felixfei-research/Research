import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

noncomputable section
namespace VirasoroCritical

/-- The log-Jacobian of an actual differentiable lift obeys the
characteristic transport equation. The time derivative of the spatial
Jacobian is supplied as the classical mixed derivative of the lift; it is
not a supplied transport identity for the logarithm. -/
theorem logjacobian_transport
    (phi jac u b : ℝ → ℝ → ℝ) (x t ut uₓ bₓ bₜ : ℝ)
    (hphi : HasDerivAt (fun s => phi s x) (u t (phi t x)) t)
    (hphix : HasDerivAt (phi t) (jac t x) x)
    (hux : HasDerivAt (u t) uₓ (phi t x))
    (hjac : HasDerivAt (fun s => jac s x) ut t)
    (hmixed : HasDerivAt (fun y => u t (phi t y)) ut x)
    (hj : 0 < jac t x)
    (hbx : HasDerivAt (b t) bₓ (phi t x))
    (hbt : HasDerivAt (fun s => b s (phi t x)) bₜ t)
    (htwo : HasFDerivAt (fun p : ℝ × ℝ => b p.1 p.2)
      (bₜ • ContinuousLinearMap.fst ℝ ℝ ℝ + bₓ • ContinuousLinearMap.snd ℝ ℝ ℝ) (t,phi t x))
    (hchar : ∀ s, b s (phi s x) = Real.log (jac s x)) :
    bₜ + u t (phi t x) * bₓ = uₓ := by
  have hm := hmixed.unique (hux.comp x hphix)
  have ht := (hasDerivAt_id t).prodMk hphi
  have hA := (htwo.comp t ht).hasDerivAt
  have hA' : HasDerivAt (fun s => b s (phi s x)) (bₜ + u t (phi t x)*bₓ) t := by
    convert hA using 1
    simp [mul_comm]
  have hB : HasDerivAt (fun s => b s (phi s x)) (ut / jac t x) t := by
    simp_rw [hchar]
    simpa [div_eq_mul_inv, mul_comm] using (Real.hasDerivAt_log (ne_of_gt hj)).comp t hjac
  rw [hA'.unique hB, hm]
  change uₓ * jac t x / jac t x = _
  exact mul_div_cancel_right₀ _ (ne_of_gt hj)
#print axioms logjacobian_transport
end VirasoroCritical
end

noncomputable section
namespace VirasoroCritical
open Set Function

theorem periodic_lift_change_of_variables
    {P : ℝ} (phi jac q : ℝ → ℝ) (hp : ∀ x, HasDerivAt phi (jac x) x)
    (hj : Continuous jac) (hper : ∀ x, phi (x+P) = phi x+P)
    (hq : Continuous q) (hqp : Periodic q P) :
    (∫ x in (0:ℝ)..P, q (phi x)*jac x) = ∫ x in (0:ℝ)..P, q x := by
  calc
    _ = ∫ x in phi 0..phi P, q x :=
      intervalIntegral.integral_comp_mul_deriv (fun x _=> hp x) hj.continuousOn hq
    _ = ∫ x in phi 0..phi 0+P, q x := by rw [show phi P = phi 0+P by simpa using hper 0]
    _ = _ := by simpa using hqp.intervalIntegral_add_eq (phi 0) 0

theorem characteristic_log_pairing
    {P : ℝ} (phi jac ell ellx ellt b bx ux : ℝ → ℝ)
    (hphix : ∀ x, HasDerivAt phi (jac x) x)
    (hjac : Continuous jac) (hper : ∀ x, phi (x+P) = phi x+P)
    (hell : ∀ x, ell x = b (phi x))
    (hellx : ∀ x, HasDerivAt ell (ellx x) x)
    (hbx : ∀ x, HasDerivAt b (bx x) x)
    (hJ : ∀ x, 0 < jac x)
    (jacT : ℝ → ℝ)
    (mixing : ∀ x, jacT x = ux (phi x)*jac x)
    (hlogT : ∀ x, ellt x = jacT x / jac x)
    (hUx : Continuous ux) (hBx : Continuous bx)
    (hUxP : Periodic ux P) (hBxP : Periodic bx P) :
    (∫ x in (0:ℝ)..P, ellt x * ellx x) = ∫ x in (0:ℝ)..P, ux x * bx x := by
  have hLx (x : ℝ) : ellx x = bx (phi x)*jac x := by
    apply (hellx x).unique
    rw [funext hell]; exact (hbx (phi x)).comp x (hphix x)
  have hLt (x : ℝ) : ellt x = ux (phi x) := by
    rw [hlogT,mixing,mul_div_cancel_right₀ _ (ne_of_gt (hJ x))]
  simp_rw [hLt,hLx,← mul_assoc]
  exact periodic_lift_change_of_variables _ _ (fun x=>ux x*bx x) hphix hjac hper
    (hUx.mul hBx) (hUxP.mul hBxP)
#print axioms characteristic_log_pairing
end VirasoroCritical
end

noncomputable section
namespace VirasoroCritical

theorem frozen_inverse_log_derivative
    (phi psi J K : ℝ → ℝ)
    (hJ : ∀ x, HasDerivAt phi (J x) x)
    (hK : ∀ x, HasDerivAt psi (K x) x)
    (hL : Function.LeftInverse psi phi) (hj : ∀ x, 0 < J x)
    (hk : ∀ x, 0 < K x)
    (ellx mx : ℝ → ℝ)
    (hℓx : ∀ x, HasDerivAt (fun y => Real.log (J y)) (ellx x) x)
    (hmx : ∀ x, HasDerivAt (fun y => Real.log (K y)) (mx x) x)
    (x : ℝ) : mx (phi x)*J x = -ellx x := by
  have he (p : ℝ) : Real.log (K (phi p)) = -Real.log (J p) := by
    have h := (hK (phi p)).comp p (hJ p)
    have h' : HasDerivAt (fun z => psi (phi z)) 1 p := by
      rw [funext hL]; exact hasDerivAt_id p
    have heq := h.unique h'
    have hh := Real.log_mul (ne_of_gt (hk (phi p))) (ne_of_gt (hj p))
    rw [heq,Real.log_one] at hh
    linarith
  have h := (hmx (phi x)).comp x (hJ x)
  have h' := (hℓx x).neg
  have h'' : HasDerivAt (fun p => Real.log (K (phi p))) (-ellx x) x := by
    simp_rw [he]
    exact h'
  exact h.unique h''
#print axioms frozen_inverse_log_derivative
end VirasoroCritical
end

noncomputable section
namespace VirasoroCritical
open Set Function MeasureTheory

/-- Derivative of the actual Bott cocycle with second factor frozen at the
base lift's inverse. It produces the minus sign in paper Eq.(1). -/
theorem frozen_bott_cocycle_derivative
    {P t ε M : ℝ} (hε : 0 < ε)
    (phi psi J K : ℝ → ℝ) (ell ellt : ℝ → ℝ → ℝ) (ellx mx : ℝ → ℝ)
    (hJ : ∀ x, HasDerivAt phi (J x) x) (hK : ∀ x, HasDerivAt psi (K x) x)
    (hJac : Continuous J) (hper : ∀ x, phi (x+P) = phi x+P)
    (hL : Function.LeftInverse psi phi) (hR : Function.RightInverse psi phi) (hj : ∀ x, 0 < J x)
    (hk : ∀ x, 0 < K x)
    (hℓx : ∀ x, HasDerivAt (fun y => Real.log (J y)) (ellx x) x)
    (hmx : ∀ x, HasDerivAt (fun y => Real.log (K y)) (mx x) x)
    (hE : ∀ s x, HasDerivAt (fun a => ell a x) (ellt s x) s)
    (hCont : ∀ s, Continuous (ell s))
    (hEt : Continuous (ellt t)) (hmxc : Continuous mx)
    (hB : ∀ s ∈ Metric.ball t ε, ∀ y, ‖ellt s (psi y) * mx y‖ ≤ M)
    (hEllTc : Continuous (fun x => ellt t x * ellx x))
    (hEllTp : Periodic (fun x => ellt t x * ellx x) P) :
    HasDerivAt (fun s => (1/2:ℝ) * (∫ y in (0:ℝ)..P, ell s (psi y)*mx y))
      (-(1/2:ℝ) * (∫ x in (0:ℝ)..P, ellt t x*ellx x)) t := by
  let F := fun s y => ell s (psi y) * mx y
  let F' := fun s y => ellt s (psi y) * mx y
  have hp : Continuous psi := continuous_iff_continuousAt.mpr fun x => (hK x).continuousAt
  have hc (s) : Continuous (F s) := ((hCont s).comp hp).mul hmxc
  have hcd : Continuous (F' t) := (hEt.comp hp).mul hmxc
  have HD := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := P) (F := F) (F' := F') (bound := fun _ => M) hε
    (Filter.Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    ((hc t).intervalIntegrable _ _)
    hcd.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y _ s hs => hB s hs y)
    (intervalIntegrable_const)
    (Filter.Eventually.of_forall fun y _ s _ => (hE s (psi y)).mul_const (mx y))).2
  have H : (∫ y in (0:ℝ)..P, F' t y) = -(∫ x in (0:ℝ)..P, ellt t x*ellx x) := by
    have hpull (x : ℝ) : F' t (phi x) * J x = -(ellt t x*ellx x) := by
      dsimp [F']
      rw [hL x, mul_assoc, frozen_inverse_log_derivative phi psi J K hJ hK hL hj hk ellx mx hℓx hmx x]
      ring
    have hJp (x : ℝ) : J (x+P) = J x := by
      have H := (hJ (x+P)).comp x ((hasDerivAt_id x).add_const P)
      have G := (hJ x).add_const P
      have G' : HasDerivAt (fun y => phi (y+P)) (J x) x := by simp_rw [hper]; exact G
      simpa using H.unique G'
    have hperF : Periodic (F' t) P := by
      intro y
      obtain ⟨x,rfl⟩ := hR.surjective y
      have H := hpull (x+P)
      have HH : ellt t (x+P) * ellx (x+P) = ellt t x * ellx x := hEllTp x
      rw [hper,hJp,HH] at H
      exact mul_right_cancel₀ (ne_of_gt (hj x)) (H.trans (hpull x).symm)
    rw [← periodic_lift_change_of_variables phi J (F' t) hJ hJac hper hcd hperF]
    simp_rw [hpull,intervalIntegral.integral_neg]
  have HD' := HD.const_mul (1/2:ℝ)
  rw [H] at HD'
  simpa only [mul_neg, neg_mul] using HD'
#print axioms frozen_bott_cocycle_derivative
end VirasoroCritical
end
