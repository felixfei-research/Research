/-
All-ground-state weak electrostatic response from variational trials.
The proof uses two finite secants, not a derivative of ground energy.
-/
import JelliumActualMixedDirichletFields

open Set MeasureTheory

noncomputable section
namespace JelliumGroundResponse

private theorem slope_sandwich {h q L K a φ₀ φp φm e₀ e : ℝ}
    (hh : 0 < h)
    (hTrialP : φp ≤ φ₀ - h*q) (hTrialM : φm ≤ φ₀ - (-h)*q)
    (hErr0 : |φ₀-a| ≤ e₀)
    (hErrP : |φp - (a-h*L-h^2*K)| ≤ e)
    (hErrM : |φm - (a-(-h)*L-(-h)^2*K)| ≤ e) :
    |q-L| ≤ h*|K| + (e₀+e)/h := by
  have h0 := (abs_le.mp hErr0).2
  have hp := (abs_le.mp hErrP).1
  have hm := (abs_le.mp hErrM).1
  have hK : h^2 * K ≤ h^2 * |K| :=
    mul_le_mul_of_nonneg_left (le_abs_self K) (sq_nonneg h)
  have hP : h * (q-L) ≤ h^2 * |K| + e₀ + e := by
    nlinarith only [h0,hp,hTrialP,hK]
  have hM : h * (L-q) ≤ h^2 * |K| + e₀ + e := by
    nlinarith only [h0,hm,hTrialM,hK]
  have hScale : h * (h*|K| + (e₀+e)/h) = h^2 * |K| + e₀ + e := by
    field_simp [hh.ne'] <;> ring
  have hUpper : q-L ≤ h*|K|+(e₀+e)/h :=
    (mul_le_mul_iff_of_pos_left hh).1 (by rw [hScale]; exact hP)
  have hLower : L-q ≤ h*|K|+(e₀+e)/h :=
    (mul_le_mul_iff_of_pos_left hh).1 (by rw [hScale]; exact hM)
  exact abs_le.2 ⟨by linarith only [hLower],hUpper⟩

/-- Both comparisons use the same selected minimizing state; the exact
energy inputs are needed at zero and at both nonzero increments. -/
theorem actual_two_sided_ground_response {U : Type*} (q : U → ℝ)
    (n : U → Measure Space) (R : ℝ) (hR : 0 < R)
    (F G : Space → ℝ) (b : Measure Space) (A B : Space → Space)
    (t h e₀ e : ℝ) (hh : 0 < h) (u : U)
    (hg : fieldForm q n (scaleProfile R F) (scaleProfile R G) t 0 u =
      groundInf q n (scaleProfile R F) (scaleProfile R G) t 0)
    (hpB : BddBelow (range (fieldForm q n (scaleProfile R F) (scaleProfile R G) t h)))
    (hmB : BddBelow (range (fieldForm q n (scaleProfile R F) (scaleProfile R G) t (-h))))
    (hErr0 : |centered q n R F G b t 0-conductorQuadratic A B t 0| ≤ e₀)
    (hErrP : |centered q n R F G b t h-conductorQuadratic A B t h| ≤ e)
    (hErrM : |centered q n R F G b t (-h)-conductorQuadratic A B t (-h)| ≤ e) :
    |weakResponse R G (n u) b-conductorSlope A B t| ≤
      h*|conductorCurvature B|+(e₀+e)/h := by
  have hExp (s : ℝ) : conductorQuadratic A B t s =
      conductorQuadratic A B t 0 - s*conductorSlope A B t - s^2*conductorCurvature B := by
    linarith only [actual_mixed_dirichlet_secant A B t s]
  exact slope_sandwich hh
    (actual_ground_inf_trial q n R hR F G b t h u hg hpB)
    (actual_ground_inf_trial q n R hR F G b t (-h) u hg hmB)
    hErr0 (by rwa [← hExp h]) (by rwa [← hExp (-h)])

/-- The direct increment bound for compact bulk profiles is linear in the
increment. It permits arbitrarily small secants at fixed R. -/
theorem actual_bulk_ground_response {U : Type*} (q : U → ℝ)
    (n : U → Measure Space) (R : ℝ) (hR : 0 < R)
    (F G : Space → ℝ) (b : Measure Space) (A B : Space → Space)
    (t δ C : ℝ) (hδ : 0 < δ) (u : U)
    (hg : fieldForm q n (scaleProfile R F) (scaleProfile R G) t 0 u =
      groundInf q n (scaleProfile R F) (scaleProfile R G) t 0)
    (hB : ∀ s, |s| ≤ δ →
      BddBelow (range (fieldForm q n (scaleProfile R F) (scaleProfile R G) t s)))
    (hInc : ∀ s, |s| ≤ δ →
      |centered q n R F G b t s - centered q n R F G b t 0 +
        s*conductorSlope A B t+s^2*conductorCurvature B| ≤ C*|s|/R) :
    |weakResponse R G (n u) b-conductorSlope A B t| ≤ C/R := by
  let d := |weakResponse R G (n u) b-conductorSlope A B t|
  let K := |conductorCurvature B|
  have hK : 0 ≤ K := abs_nonneg _
  change d ≤ C/R
  by_contra! hd
  let h := min (δ/2) ((d-C/R)/(2*(K+1)))
  have hDen : 0 < 2*(K+1) := by positivity
  have hh : 0 < h := lt_min_iff.2 ⟨by linarith,div_pos (sub_pos.2 hd) hDen⟩
  have hhδ : h ≤ δ := (min_le_left _ _).trans (by linarith)
  have hp : |h| ≤ δ := by rwa [abs_of_pos hh]
  have hm : |-h| ≤ δ := by rwa [abs_neg,abs_of_pos hh]
  have heP := hInc h hp
  have heM := hInc (-h) hm
  rw [abs_of_pos hh] at heP
  rw [abs_neg,abs_of_pos hh] at heM
  have hP : |centered q n R F G b t h -
      (centered q n R F G b t 0-h*conductorSlope A B t-h^2*conductorCurvature B)| ≤
      C*h/R := by
    have he : centered q n R F G b t h -
        (centered q n R F G b t 0-h*conductorSlope A B t-h^2*conductorCurvature B) =
        centered q n R F G b t h-centered q n R F G b t 0+
          h*conductorSlope A B t+h^2*conductorCurvature B := by ring
    rw [he]
    exact heP
  have hM : |centered q n R F G b t (-h) -
      (centered q n R F G b t 0-(-h)*conductorSlope A B t-(-h)^2*conductorCurvature B)| ≤
      C*h/R := by
    have he : centered q n R F G b t (-h) -
        (centered q n R F G b t 0-(-h)*conductorSlope A B t-(-h)^2*conductorCurvature B) =
        centered q n R F G b t (-h)-centered q n R F G b t 0+
          (-h)*conductorSlope A B t+(-h)^2*conductorCurvature B := by ring
    rw [he]
    exact heM
  have hD := slope_sandwich (h := h) (K := conductorCurvature B) (e₀ := 0) hh
    (actual_ground_inf_trial q n R hR F G b t h u hg (hB h hp))
    (actual_ground_inf_trial q n R hR F G b t (-h) u hg (hB (-h) hm))
    (show |centered q n R F G b t 0-centered q n R F G b t 0| ≤ 0 by simp)
    hP hM
  have hCancel : (0+C*h/R)/h = C/R := by field_simp [hR.ne',hh.ne'] <;> ring
  rw [hCancel] at hD
  change d ≤ h*K+C/R at hD
  have hSmall : h*(2*(K+1)) ≤ d-C/R := (le_div_iff₀ hDen).1 (min_le_right _ _)
  have hNonNeg : 0 ≤ h*K := mul_nonneg hh.le hK
  nlinarith only [hSmall,hD,hNonNeg,hh]

end JelliumGroundResponse

#print axioms JelliumGroundResponse.actual_two_sided_ground_response
#print axioms JelliumGroundResponse.actual_bulk_ground_response
