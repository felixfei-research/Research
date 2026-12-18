import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Set Filter
open scoped Topology
noncomputable section
namespace EndoSpray

def directHeat (q x : ℝ) : ℝ := Real.exp (-q / x^2)
def dualHeat (q x : ℝ) : ℝ := x * Real.exp (-q*x^2)

theorem directD (q x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (directHeat q) (Real.exp (-q/x^2)*(2*q/x^3)) x := by
  have h := ((hasDerivAt_const x (-q)).div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hx)).exp
  convert h using 1
  simp
  field_simp

theorem directDD (q x : ℝ) (hx : x ≠ 0) :
    deriv (deriv (directHeat q)) x =
      Real.exp (-q/x^2) * (2*q*(2*q-3*x^2)/x^6) := by
  have h₁ := directD q x hx
  have h₂ := (hasDerivAt_const x (2*q)).div ((hasDerivAt_id x).pow 3) (pow_ne_zero 3 hx)
  have h := h₁.mul h₂
  have He : (fun y => directHeat q y * (2*q/y^3)) =ᶠ[𝓝 x] deriv (directHeat q) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (directD q y hy).deriv.symm
  rw [(h.congr_of_eventuallyEq He.symm).deriv]
  unfold directHeat
  simp
  field_simp
  ring

theorem dualD (q x : ℝ) :
    HasDerivAt (dualHeat q) (Real.exp (-q*x^2)*(1-2*q*x^2)) x := by
  have h := (hasDerivAt_id x).mul (((hasDerivAt_id x).pow 2).const_mul (-q)).exp
  convert h using 1
  simp
  ring

set_option maxHeartbeats 800000 in
theorem dualDD (q x : ℝ) :
    deriv (deriv (dualHeat q)) x =
      Real.exp (-q*x^2)*(2*q*x*(2*q*x^2-3)) := by
  have h₁ : HasDerivAt (fun y : ℝ => Real.exp (-q*y^2)) (Real.exp (-q*x^2)*(-q*(2*x))) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul (-q)).exp using 1
    simp
  have h₂ : HasDerivAt (fun y : ℝ => 1-2*q*y^2) (-(2*q*(2*x))) x := by
    convert (hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id x).pow 2).const_mul (2*q)) using 1
    simp
  have h := h₁.mul h₂
  have heq : (fun y => Real.exp (-q*y^2)*(1-2*q*y^2)) =ᶠ[𝓝 x] deriv (dualHeat q) :=
    Filter.Eventually.of_forall fun y => (dualD q y).deriv.symm
  calc
    _ = _ := (h.congr_of_eventuallyEq heq.symm).deriv
    _ = _ := by ring


theorem strictDirect {q l r : ℝ} (hl : 0 < l) (hq : 0 < q)
    (h : ∀ x ∈ Icc l r, 3*x^2 < 2*q) : StrictConvexOn ℝ (Icc l r) (directHeat q) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Icc l r)
  · exact fun x hx => (directD q x (hl.trans_le hx.1).ne').continuousAt.continuousWithinAt
  · intro x hx
    change 0 < deriv (deriv (directHeat q)) x
    have hx' := hl.trans_le hx.1
    rw [directDD q x hx'.ne']
    have hh := sub_pos.mpr (h x hx)
    positivity

theorem strictDual {q l r : ℝ} (hl : 0 < l) (hq : 0 < q)
    (h : ∀ x ∈ Icc l r, 3 < 2*q*x^2) : StrictConvexOn ℝ (Icc l r) (dualHeat q) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Icc l r)
  · exact fun x hx => (dualD q x).continuousAt.continuousWithinAt
  · intro x hx
    change 0 < deriv (deriv (dualHeat q)) x
    rw [dualDD]
    have hx' := hl.trans_le hx.1
    have hh := sub_pos.mpr (h x hx)
    positivity

#print axioms strictDirect
#print axioms strictDual
