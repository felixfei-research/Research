import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

open Set MeasureTheory Finset intervalIntegral

noncomputable section
namespace MZBlockBias

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem guarded_left_cell_sum (F : ℝ → E) (Q : ℕ → E) (D : ℝ → ℝ)
    (h : ℝ) (hh : 0 ≤ h) (N : ℕ) (hF : Continuous F) (hD : Continuous D)
    (hpoint : ∀ k < N, ∀ τ ∈ Icc ((k : ℝ)*h) (((k+1 : ℕ) : ℝ)*h),
      ‖Q k-F τ‖ ≤ D τ) :
    ‖(∑ k ∈ range N, h • Q k) - ∫ t in (0 : ℝ)..(N:ℝ)*h, F t‖
      ≤ ∫ t in (0 : ℝ)..(N:ℝ)*h, D t := by
  let a : ℕ → ℝ := fun k => (k:ℝ)*h
  have hFsum : ∑ k ∈ range N, (∫ t in a k..a (k+1), F t) =
      ∫ t in (0 : ℝ)..(N:ℝ)*h, F t := by
    simpa [a] using (sum_integral_adjacent_intervals (a:=a) (n:=N) (f:=F)
      (fun _ _ => hF.intervalIntegrable _ _))
  have hDsum : ∑ k ∈ range N, (∫ t in a k..a (k+1), D t) =
      ∫ t in (0 : ℝ)..(N:ℝ)*h, D t := by
    simpa [a] using (sum_integral_adjacent_intervals (a:=a) (n:=N) (f:=D)
      (fun _ _ => hD.intervalIntegrable _ _))
  rw [← hFsum, ← hDsum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro k hk
  have hka : a k ≤ a (k+1) := by
    dsimp [a]
    gcongr
    omega
  have he : a (k+1)-a k=h := by simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hQ : IntervalIntegrable (fun _ : ℝ => Q k) volume (a k) (a (k+1)) :=
    continuous_const.intervalIntegrable _ _
  rw [← he, ← integral_const (a:=a k) (b:=a (k+1)) (Q k)]
  rw [← integral_sub hQ (hF.intervalIntegrable _ _)]
  apply (intervalIntegral.norm_integral_le_integral_norm hka).trans
  exact intervalIntegral.integral_mono_on hka
    ((continuous_const.sub hF).norm.intervalIntegrable _ _)
    (hD.intervalIntegrable _ _)
    (hpoint k (mem_range.mp hk))

def taper (T t : ℝ) : ℝ := max (1-t/T) 0

theorem taper_shift_point (T t : ℝ) (hT : 0 < T) (ht : 0 ≤ t) :
    0 ≤ Real.exp (-(t/T)) - taper T t ∧
    Real.exp (-(t/T)) - taper T t ≤ (t/T)^2/2 := by
  let x := t/T
  have hx : 0 ≤ x := div_nonneg ht hT.le
  let f : ℝ → ℝ := fun r => 1-r+r^2/2-Real.exp (-r)
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      have hd : HasDerivAt f (-1+y+Real.exp (-y)) y := by
        convert (((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y)).add
          (((hasDerivAt_id y).pow 2).div_const 2)).sub
          ((Real.hasDerivAt_exp (-y)).comp y ((hasDerivAt_id y).neg)) using 1
        simp only [id_eq]
        ring
      rw [hd.deriv]
      linarith [Real.one_sub_le_exp_neg y]
  have hf := hmono (show (0:ℝ) ∈ Set.Ici 0 by simp) (show x ∈ Set.Ici 0 from hx) hx
  simp [f] at hf
  change 0 ≤ Real.exp (-x) - max (1-x) 0 ∧
    Real.exp (-x) - max (1-x) 0 ≤ x^2/2
  constructor
  · exact sub_nonneg.mpr (max_le (Real.one_sub_le_exp_neg x) (Real.exp_nonneg _))
  · by_cases h₁ : x≤1
    · rw [max_eq_left (by linarith : 0 ≤ 1-x)]; linarith
    · rw [max_eq_right (by linarith : 1-x ≤ 0)]; linarith

def laplaceInput [NormedSpace ℂ E] (C : ℝ → E) (z : ℂ) (t : ℝ) : E :=
  Complex.exp (-z*(t:ℂ)) • C t

def taperedInput [NormedSpace ℂ E] (C : ℝ → E) (z : ℂ) (T t : ℝ) : E :=
  (taper T t : ℂ) • laplaceInput C z t

theorem taper_actual_shift [NormedSpace ℂ E] (C : ℝ → E) (hC : Continuous C)
    (M γ T : ℝ) (hM : 0 ≤ M) (hγ : 0 < γ) (hT : 0 < T)
    (decay : ∀ t ≥ 0, ‖C t‖ ≤ M*Real.exp (-γ*t))
    (z : ℂ) (hz : -γ/4 ≤ z.re) :
    ‖(∫ t in Ioi (0:ℝ), taperedInput C z T t) -
      (∫ t in Ioi (0:ℝ), laplaceInput C (z + ((1/T:ℝ):ℂ)) t)‖
      ≤ (M/((γ/4)^2*T^2))/(γ/2) := by
  let a := γ/4
  have ha : 0 < a := by dsimp [a]; positivity
  let pref := M/(a^2*T^2)
  let D : ℝ → ℝ := fun t => pref*Real.exp (-(γ/2)*t)
  let B : ℝ → E := taperedInput C z T
  let L : ℝ → E := laplaceInput C (z + ((1/T:ℝ):ℂ))
  have hB : Continuous B := by unfold B taperedInput taper laplaceInput; fun_prop
  have hL : Continuous L := by unfold L laplaceInput; fun_prop
  have hdec (t : ℝ) (ht : 0 ≤ t) :
      ‖laplaceInput C z t‖ ≤ M*Real.exp (-(3*γ/4)*t) := by
    unfold laplaceInput
    rw [norm_smul, Complex.norm_exp]
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    calc
      _ ≤ Real.exp (-z.re*t)*(M*Real.exp (-γ*t)) :=
        mul_le_mul_of_nonneg_left (decay _ ht) (Real.exp_nonneg _)
      _ = M*Real.exp (-(γ+z.re)*t) := by rw [← mul_left_comm, ← Real.exp_add]; congr 2 <;> ring
      _ ≤ _ := by gcongr; nlinarith
  have hLform (t : ℝ) : L t = (Real.exp (-(t/T)):ℂ) • laplaceInput C z t := by
    unfold L laplaceInput
    rw [Complex.ofReal_exp, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hmajor := (integrableOn_exp_mul_Ioi (a:= -(3*γ/4)) (by linarith) 0).const_mul M
  have hBi : IntegrableOn B (Ioi 0) := by
    refine hmajor.mono' hB.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := ht.le
    have hta : taper T t ≤ 1 := max_le (by linarith [div_nonneg ht' hT.le]) (by norm_num)
    unfold B taperedInput
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ taper T t from le_max_right _ _)]
    exact (mul_le_mul_of_nonneg_right hta (norm_nonneg _)).trans (by simpa using hdec t ht')
  have hLi : IntegrableOn L (Ioi 0) := by
    refine hmajor.mono' hL.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := ht.le
    rw [hLform, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hta : Real.exp (-(t/T)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht' hT.le))
    exact (mul_le_mul_of_nonneg_right hta (norm_nonneg _)).trans (by simpa using hdec t ht')
  have hDi : IntegrableOn D (Ioi 0) := (integrableOn_exp_mul_Ioi (by linarith : -(γ/2)<0) 0).const_mul pref
  have hpt (t : ℝ) (ht : 0 ≤ t) : ‖B t - L t‖ ≤ D t := by
    obtain ⟨hp,hq⟩ := taper_shift_point T t hT ht
    rw [hLform]
    unfold B taperedInput
    rw [← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hp)), neg_sub]
    calc
      _ ≤ ((t/T)^2/2)* (M*Real.exp (-(3*γ/4)*t)) := by
        exact mul_le_mul hq (hdec t ht) (norm_nonneg _) (by positivity)
      _ = pref*((a*t)^2/2)*Real.exp (-(3*γ/4)*t) := by
        unfold pref
        field_simp
      _ ≤ pref*Real.exp (a*t)*Real.exp (-(3*γ/4)*t) := by
        have hh := Real.pow_div_factorial_le_exp (a*t) (mul_nonneg ha.le ht) 2
        norm_num at hh
        gcongr
      _ = _ := by
        unfold D
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [a]
        ring
  change ‖(∫ t in Ioi (0:ℝ), B t) - ∫ t in Ioi (0:ℝ), L t‖≤_
  rw [← MeasureTheory.integral_sub hBi hLi]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), D t := by
      apply integral_mono_ae (hBi.sub hLi).norm hDi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hpt t ht.le
    _ = _ := by
      unfold D pref a
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -(γ/2)<0)]
      simp
      ring

#print axioms guarded_left_cell_sum
#print axioms taper_shift_point
end MZBlockBias

#print axioms MZBlockBias.taper_actual_shift
