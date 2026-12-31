import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

noncomputable section
open Set
namespace FA1FLine

def entropyScalarDefect (h t : ℝ) : ℝ :=
  (2+h)*(t-1)^2 - (2*t^2*Real.log t-t^2+1)

def entropyScalarDefectDeriv (h t : ℝ) : ℝ :=
  2*(2+h)*(t-1)-4*t*Real.log t

private theorem entropyScalarDefect_hasDerivAt (h : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (entropyScalarDefect h) (entropyScalarDefectDeriv h t) t := by
  have A := ((hasDerivAt_id t).sub_const 1).pow 2
  have B := (hasDerivAt_id t).pow 2
  have C := (B.const_mul 2).mul (Real.hasDerivAt_log ht.ne')
  convert (A.const_mul (2+h)).sub ((C.sub B).add_const 1) using 1 <;>
    simp [entropyScalarDefect,entropyScalarDefectDeriv] <;> field_simp <;> ring

private theorem entropyScalarDefectDeriv_hasDerivAt (h : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (entropyScalarDefectDeriv h) (2*h-4*Real.log t) t := by
  have A := ((hasDerivAt_id t).sub_const 1).const_mul (2*(2+h))
  have B := ((hasDerivAt_id t).const_mul 4).mul (Real.hasDerivAt_log ht.ne')
  convert A.sub B using 1 <;>
    simp [entropyScalarDefectDeriv] <;> field_simp <;> ring

theorem entropy_scalar_bound {h t : ℝ} (hh : 0≤h) (ht : 0≤t)
    (H : t≤Real.exp (h/2)) :
    t^2*Real.log (t^2)-t^2+1 ≤ (2+h)*(t-1)^2 := by
  rw [Real.log_pow]
  push_cast
  suffices Q : 0≤entropyScalarDefect h t by
    unfold entropyScalarDefect at Q
    nlinarith
  let d := entropyScalarDefect h
  let E := Real.exp (h/2)
  have d0 : d 1 = 0 := by simp [d,entropyScalarDefect]
  have hd : HasDerivAt d 0 1 := by
    simpa [d,entropyScalarDefectDeriv] using entropyScalarDefect_hasDerivAt h (show (0:ℝ)<1 by norm_num)
  have D : ConvexOn ℝ (Ioc 0 E) d := by
    apply convexOn_of_deriv2_nonneg (convex_Ioc ..)
    · have C : Continuous d := by
        have C1 : Continuous (fun t : ℝ => t * (t*Real.log t)) :=
          continuous_id.mul Real.continuous_mul_log
        have C2 : Continuous (fun t : ℝ => (2+h)*(t-1)^2 -
              (2*(t*(t*Real.log t))-t^2+1)) := by fun_prop
        convert C2 using 1
        ext x
        simp [d,entropyScalarDefect]
        ring
      exact C.continuousOn
    · intro x hx
      have hx' := interior_subset hx
      exact ((entropyScalarDefect_hasDerivAt h hx'.1).differentiableAt).differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hx0 : 0 < x := hx'.1
      have Hder : (deriv d) =ᶠ[nhds x] entropyScalarDefectDeriv h := by
        filter_upwards [Ioi_mem_nhds hx0] with y hy
        exact (entropyScalarDefect_hasDerivAt h hy).deriv
      exact ((entropyScalarDefectDeriv_hasDerivAt h hx0).congr_of_eventuallyEq Hder).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Ioc 0 E := interior_subset hx
      have hx0 : 0<x := hx'.1
      have Hder : (deriv d) =ᶠ[nhds x] entropyScalarDefectDeriv h := by
        filter_upwards [Ioi_mem_nhds hx0] with y hy
        exact (entropyScalarDefect_hasDerivAt h hy).deriv
      rw [Function.iterate_succ_apply',Function.iterate_one,
        ((entropyScalarDefectDeriv_hasDerivAt h hx0).congr_of_eventuallyEq Hder).deriv]
      have A : Real.log x ≤ h/2 := by
        rw [← Real.log_exp (h/2)]
        exact Real.log_le_log hx0 hx'.2
      linarith
  have hE : (1:ℝ)≤E := by
    dsimp [E]; rw [Real.one_le_exp_iff]; linarith
  by_cases ht0 : t=0
  · subst t; simp [entropyScalarDefect]; linarith
  have htm : t ∈ Ioc 0 E := ⟨lt_of_le_of_ne ht (Ne.symm ht0),H⟩
  have h1m : (1:ℝ) ∈ Ioc 0 E := ⟨by norm_num,hE⟩
  rcases lt_trichotomy t 1 with hlt|heq|hgt
  · have L := D.slope_le_of_hasDerivAt htm h1m hlt hd
    rw [slope_def_field,d0] at L
    have K := (div_le_iff₀ (sub_pos.mpr hlt)).mp L
    linarith
  · subst t; exact d0.ge
  · have L := D.le_slope_of_hasDerivAt h1m htm hgt hd
    rw [slope_def_field,d0] at L
    have K := (le_div_iff₀ (sub_pos.mpr hgt)).mp L
    linarith

#print axioms entropy_scalar_bound
end FA1FLine
