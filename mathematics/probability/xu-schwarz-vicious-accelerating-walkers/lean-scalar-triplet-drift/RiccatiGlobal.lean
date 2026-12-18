import RiccatiConvex
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Deriv

open Real Set Filter Function
open scoped ContDiff Topology
noncomputable section
namespace XuSchwarz

theorem riccati_global_positive_curvature {F : ℝ → ℝ} (hs : ContDiff ℝ ∞ F)
    (hF : ∀ u, 0<F u) (hR : ∀ u, deriv F u = R u (F u))
    (hLine : ∀ᶠ u in atTop, 2*u<F u)
    (hRight : ∀ᶠ u in atTop, 0<deriv (deriv F) u)
    (hLeft : ∀ᶠ u in atTop, 0<deriv (deriv F) (-u)) :
    ∀ u, 0<deriv (deriv F) u := by
  let K := deriv (deriv F)
  have hKs := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hs).2).2
  have hKd : Differentiable ℝ K := hKs.differentiable (by simp)
  have hRoot {u : ℝ} (hu : u≠0) (hK : K u=0) :
      deriv K u = -(F u*(F u/u-2)*((F u/u)^2-2*(F u/u)+4))/(2*(F u/u-1)^2) := by
    apply riccati_curvature_root hu (hF u)
    · exact hK.symm.trans (riccati_second hs hR u)
    · have HH := riccati_third hs hR u
      change deriv K u = _ at HH
      rw [show deriv (deriv F) u = 0 from hK,mul_zero,add_zero] at HH
      exact HH
  have hposRoot {u : ℝ} (hu : 0<u) (hK : K u=0) : deriv K u < 0 := by
    have H := riccati_above_line hs hR hLine hu
    have H' : 2 < F u/u := (lt_div_iff₀ hu).mpr (by linarith)
    rw [hRoot hu.ne' hK]
    have h0 : 0 < F u/u-2 := sub_pos.mpr H'
    have h1 : 0 < (F u/u)^2-2*(F u/u)+4 := by nlinarith [sq_nonneg (F u/u-1)]
    have h2 : F u/u-1 ≠ 0 := by linarith
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos (hF u) h0) h1))
      (mul_pos (by norm_num) (sq_pos_of_ne_zero h2))
  have hnegRoot {u : ℝ} (hu : u<0) (hK : K u=0) : 0 < deriv K u := by
    have H' : F u/u < 0 := div_neg_of_pos_of_neg (hF u) hu
    rw [hRoot hu.ne hK]
    have h0 : F u/u-2 < 0 := by linarith
    have h1 : 0 < (F u/u)^2-2*(F u/u)+4 := by nlinarith [sq_nonneg (F u/u-1)]
    have h2 : F u/u-1 ≠ 0 := by linarith
    exact div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hF u) h0) h1))
      (mul_pos (by norm_num) (sq_pos_of_ne_zero h2))
  intro u
  rcases lt_trichotomy u 0 with h|rfl|h
  · let M := fun x : ℝ => K (-x)
    have hM : Differentiable ℝ M := hKd.comp differentiable_neg
    change 0 < K u
    by_contra! H
    obtain ⟨b,hb,hMb⟩ := ((eventually_gt_atTop (-u)).and hLeft).exists
    have H0 : M (-u) ≤ 0 := by simpa [M] using H
    refine no_upcrossing hM.continuous hb H0 hMb ?_ hM
    intro x hx h0
    change K (-x)=0 at h0
    have hX : -x<0 := by have HH := hx.1; linarith
    unfold M
    rw [deriv_comp_neg]
    exact neg_neg_of_pos (hnegRoot hX h0)
  · rw [riccati_second hs hR]; simp
    have H := hF 0; positivity
  · change 0<K u
    by_contra! H
    obtain ⟨b,hb,hKb⟩ := ((eventually_gt_atTop u).and hRight).exists
    exact no_upcrossing hKd.continuous hb H hKb
      (fun x hx h0 => hposRoot (h.trans_le hx.1) h0) hKd

#print axioms riccati_global_positive_curvature
end XuSchwarz
