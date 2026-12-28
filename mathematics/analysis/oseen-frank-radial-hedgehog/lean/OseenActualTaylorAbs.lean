import OseenActualTaylorTails
open Real Set
noncomputable section
namespace OseenRecovery

theorem middleSerr_even (x : ℝ) : middleSerr (-x)=middleSerr x := by simp [middleSerr,Real.sin_neg,Real.cos_neg]; ring
theorem middleVerr_odd (x : ℝ) : middleVerr (-x) = -middleVerr x := by simp [middleVerr,Real.sin_neg,Real.cos_neg]; ring
theorem c4_even (x : ℝ) : c4 (-x)=c4 x := by simp [c4,Real.cos_neg]; ring
theorem s5_odd (x : ℝ) : s5 (-x) = -s5 x := by simp [s5,Real.sin_neg]; ring

theorem absoluteBoundsFromParity (f : ℝ→ℝ) (n : ℕ) (C : ℝ)
    (hpar : ∀ x, |f (-x)| = |f x|)
    (hb : ∀ x∈Icc (0:ℝ) 1, 0≤f x ∧ f x≤|x|^n/C)
    (x : ℝ) (hx:|x|≤1) :
    |f x|≤|x|^n/C := by
  by_cases h : 0≤x
  · have h' := hb x ⟨h,by simpa [abs_of_nonneg h] using hx⟩
    rw [abs_of_nonneg h'.1]; exact h'.2
  · have hn : 0≤-x := by linarith
    have h' := hb (-x) ⟨hn,by rw [←abs_of_nonneg hn,abs_neg]; exact hx⟩
    have h'' : |f (-x)|≤|-x|^n/C := by rw [abs_of_nonneg h'.1]; exact h'.2
    simpa [hpar,abs_neg] using h''

theorem middleSerr_abs (x : ℝ) (hx : |x|≤1) :
    |middleSerr x|≤|x|^6/720 :=
  absoluteBoundsFromParity middleSerr 6 720 (fun y => by rw [middleSerr_even])
    (fun y hy => by simpa [abs_of_nonneg hy.1] using middleSerr_bounds_nonneg y hy) x hx

theorem middleVerr_abs (x : ℝ) (hx : |x|≤1) :
    |middleVerr x|≤|x|^5/80 :=
  absoluteBoundsFromParity middleVerr 5 80 (fun y => by rw [middleVerr_odd,abs_neg])
    (fun y hy => by simpa [abs_of_nonneg hy.1] using middleVerr_bounds_nonneg y hy) x hx

theorem c4_abs (x : ℝ) (hx : |x|≤1) :
    |c4 x|≤|x|^6/720 :=
  absoluteBoundsFromParity c4 6 720 (fun y => by rw [c4_even])
    (fun y hy => by simpa [abs_of_nonneg hy.1] using c4_bounds y hy) x hx

theorem s5_abs (x : ℝ) (hx : |x|≤1) :
    |s5 x|≤|x|^7/5040 :=
  absoluteBoundsFromParity s5 7 5040 (fun y => by rw [s5_odd,abs_neg])
    (fun y hy => by simpa [abs_of_nonneg hy.1] using s5_bounds y hy) x hx

#print axioms middleSerr_abs
#print axioms middleVerr_abs
#print axioms c4_abs
#print axioms s5_abs
end OseenRecovery
