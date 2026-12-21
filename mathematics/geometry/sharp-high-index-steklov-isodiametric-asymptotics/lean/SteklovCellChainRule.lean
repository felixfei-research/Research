import SteklovVerticalGlue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
Actual Cartesian derivatives of the triangular physical cell chart and
a uniform scalar Dirichlet-energy comparison.  No supplied derivative
formula or finite coefficient matrix replaces the true derivatives.
-/
noncomputable section
open MeasureTheory Set
open scoped Interval

namespace SharpSteklov

theorem hasDerivAt_affine_vertical_coordinate {a c : ℝ → ℝ} {a' c' x z : ℝ}
    (ha : HasDerivAt a a' x) (hc : HasDerivAt c c' x) (han : a x ≠ 0) :
    HasDerivAt (fun s : ℝ => (z-c s)/a s)
      (-(c' + a'*((z-c x)/a x))/(a x)) x := by
  have hk : HasDerivAt (fun s : ℝ => z-c s) (-c') x := by
    simpa only [zero_sub] using (hasDerivAt_const x z).sub hc
  have hd := hk.fun_div ha han
  have e : ((-c') * a x - (z-c x)*a')/(a x)^2 =
      -(c' + a'*((z-c x)/a x))/(a x) := by
    field_simp [han] <;> ring
  simpa only [e] using hd

/-- Derivative along a genuine differentiable curve (s, g(s)) in a row/cell chart. -/
theorem deriv_planar_graph {u : PlanarTest} {g : ℝ → ℝ}
    {x g' : ℝ} {du : (ℝ × ℝ) →L[ℝ] ℝ}
    (hu : HasFDerivAt (fun z : ℝ × ℝ => u z.1 z.2) du (x,g x))
    (hg : HasDerivAt g g' x) :
    deriv (fun s : ℝ => u s (g s)) x =
      deriv (fun s : ℝ => u s (g x)) x + g' * deriv (u x) (g x) := by
  have g₁ : HasDerivAt (fun s : ℝ => (s,g x)) (1,0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x (g x))
  have g₂ : HasDerivAt (fun s : ℝ => (x,s)) (0,1) (g x) :=
    (hasDerivAt_const (g x) x).prodMk (hasDerivAt_id (g x))
  have g₃ : HasDerivAt (fun s : ℝ => (s,g s)) (1,g') x :=
    (hasDerivAt_id x).prodMk hg
  have d₁ : HasDerivAt (fun s : ℝ => u s (g x)) (du (1,0)) x := by
    simpa only [Function.comp_apply] using (HasFDerivAt.comp_hasDerivAt x hu g₁)
  have d₂ : HasDerivAt (u x) (du (0,1)) (g x) := by
    simpa only [Function.comp_apply] using (HasFDerivAt.comp_hasDerivAt (g x) hu g₂)
  have dg : HasDerivAt (fun s : ℝ => u s (g s)) (du (1,g')) x := by
    simpa only [Function.comp_apply] using (HasFDerivAt.comp_hasDerivAt x hu g₃)
  rw [dg.deriv,d₁.deriv,d₂.deriv]
  have e : ((1,g') : ℝ × ℝ) = (1,0) + g' • (0,1) := by ext <;> simp
  rw [e,map_add,map_smul,smul_eq_mul]

theorem deriv_affineVerticalTest_x {a c : ℝ → ℝ} {u : PlanarTest} {a' c' x z : ℝ}
    {du : (ℝ × ℝ) →L[ℝ] ℝ}
    (ha : HasDerivAt a a' x) (hc : HasDerivAt c c' x) (han : a x ≠ 0)
    (hu : HasFDerivAt (fun p : ℝ × ℝ => u p.1 p.2) du (x,(z-c x)/a x)) :
    deriv (fun s : ℝ => affineVerticalTest a c u s z) x =
      deriv (fun s : ℝ => u s ((z-c x)/a x)) x -
      ((c'+a'*((z-c x)/a x))/(a x)) * deriv (u x) ((z-c x)/a x) := by
  have hg := hasDerivAt_affine_vertical_coordinate (z := z) ha hc han
  simpa only [affineVerticalTest,neg_div,neg_mul,sub_eq_add_neg] using deriv_planar_graph hu hg

theorem deriv_affineVerticalTest_y {a c : ℝ → ℝ} {u : PlanarTest} {x z : ℝ}
    (hu : DifferentiableAt ℝ (u x) ((z-c x)/a x)) :
    deriv (affineVerticalTest a c u x) z = deriv (u x) ((z-c x)/a x)/(a x) := by
  have hd : HasDerivAt (fun s : ℝ => (s-c x)/a x) (1/a x) z := by
    simpa only [sub_zero] using ((hasDerivAt_id z).sub (hasDerivAt_const z (c x))).div_const (a x)
  have e := (hu.hasDerivAt.comp z hd).deriv
  simpa [affineVerticalTest,Function.comp_def,div_eq_mul_inv] using e

/-- The exact energy comparison from the affine inverse chart. -/
theorem triangular_cell_energy_le {a b A p q : ℝ} (ha : 0 < a)
    (h₁ : a+|b| ≤ A) (h₂ : (1+b^2)/a+|b| ≤ A) :
    a*((p-(b/a)*q)^2+(q/a)^2) ≤ A*(p^2+q^2) := by
  have hpq : |2*p*q| ≤ p^2+q^2 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (p+q)],by nlinarith [sq_nonneg (p-q)]⟩
  have hcross : -2*b*p*q ≤ |b| * (p^2+q^2) := calc
    _ ≤ |-2*b*p*q| := le_abs_self _
    _ = |b| * |2*p*q| := by
      rw [show -2*b*p*q = (-b)*(2*p*q) by ring,abs_mul,abs_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpq (abs_nonneg b)
  have e : a*((p-(b/a)*q)^2+(q/a)^2) =
      a*p^2 + (-2*b*p*q) + ((1+b^2)/a)*q^2 := by
    field_simp [ha.ne'] <;> ring
  calc
    _ ≤ (a+|b|)*p^2+((1+b^2)/a+|b|)*q^2 := by rw [e]; nlinarith [hcross]
    _ ≤ A*p^2 + A*q^2 :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg p))
        (mul_le_mul_of_nonneg_right h₂ (sq_nonneg q))
    _ = _ := by ring

theorem triangular_cell_energy_near_identity {a b η p q : ℝ}
    (hη : 0 ≤ η) (hsmall : η ≤ 1/2) (ha₁ : 1-η ≤ a) (ha₂ : a ≤ 1+η) (hb : |b| ≤ η) :
    a*((p-(b/a)*q)^2+(q/a)^2) ≤ (1+4*η)*(p^2+q^2) := by
  have ha : 0 < a := by linarith
  apply triangular_cell_energy_le ha
  · linarith
  · have hb2 : b^2 ≤ η^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg b) hη).mpr hb
    have hη2 : η*η ≤ (1/2)*η := mul_le_mul_of_nonneg_right hsmall hη
    have hN : 1+b^2 ≤ (1+3*η)*(1-η) := by nlinarith
    have hA : (1+3*η)*(1-η) ≤ (1+3*η)*a :=
      mul_le_mul_of_nonneg_left ha₁ (by positivity)
    have hd : (1+b^2)/a ≤ 1+3*η := (div_le_iff₀ ha).2 (hN.trans hA)
    linarith

#print axioms deriv_affineVerticalTest_x
#print axioms triangular_cell_energy_near_identity

end SharpSteklov
