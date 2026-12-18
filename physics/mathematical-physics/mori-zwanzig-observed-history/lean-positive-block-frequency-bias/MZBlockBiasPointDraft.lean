import MZBlockBiasDraft
import MZBlockBiasCellDraft

open Set MeasureTheory
noncomputable section
namespace MZBlockBias

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem taper_mem (T t : ℝ) (hT : 0 < T) (ht : 0 ≤ t) :
    0 ≤ taper T t ∧ taper T t ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [div_nonneg ht hT.le]) (by norm_num)⟩

theorem taper_ordered_diff (T s t h : ℝ) (hT : 1 ≤ T) (hst : s ≤ t) (hδ : t-s≤h) :
    |taper T s-taper T t|≤h := by
  have Tpos : 0<T := by linarith
  have hh : 0≤h := by linarith
  have ha : 1-t/T ≤ 1-s/T := by gcongr
  unfold taper
  rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max ha le_rfl))]
  rcases le_total (1-s/T) 0 with hs|hs
  · rw [max_eq_right hs,max_eq_right (ha.trans hs),sub_self]; exact hh
  · rw [max_eq_left hs]
    have hd : (t-s)/T ≤ h := (div_le_iff₀ Tpos).mpr (by nlinarith)
    have he : 1-s/T - (1-t/T) = (t-s)/T := by ring
    linarith [le_max_left (1-t/T) (0:ℝ)]

def baseWeight (z : ℂ) (t : ℝ) : ℂ := Complex.exp (-z*(t:ℂ))
def actualWeight (z : ℂ) (h : ℝ) (k : ℕ) : ℂ := (1+h*z)⁻¹^(k+1)
def weightedTaper (z : ℂ) (T t : ℝ) : ℂ := (taper T t:ℂ) * baseWeight z t

theorem baseWeight_norm (γ : ℝ) (z : ℂ) (hz : -γ/4 ≤ z.re) (t : ℝ) (ht : 0 ≤ t) :
    ‖baseWeight z t‖ ≤ Real.exp ((γ/4)*t) := by
  unfold baseWeight
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  nlinarith

theorem baseWeight_change (γ B h s t : ℝ) (z : ℂ) (hzre : -γ/4 ≤ z.re) (hz : ‖z‖ ≤ B)
    (hh : 0 ≤ h) (hb : h*B ≤ 1) (hs : 0 ≤ s) (hst : s ≤ t) (hδ : t-s ≤ h) :
    ‖baseWeight z s - baseWeight z t‖ ≤ 2*B*h * Real.exp ((γ/4)*t) := by
  have ht : 0 ≤ t := hs.trans hst
  have bnn : 0 ≤ B := (norm_nonneg z).trans hz
  have hprod : ‖z*((t-s:ℝ):ℂ)‖ ≤ h*B := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hst)]
    nlinarith
  have he : baseWeight z s - baseWeight z t =
      (Complex.exp (z*((t-s:ℝ):ℂ))-1) * baseWeight z t := by
    unfold baseWeight
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he,norm_mul]
  exact mul_le_mul ((Complex.norm_exp_sub_one_le (hprod.trans hb)).trans (by linarith))
    (baseWeight_norm γ z hzre t ht) (norm_nonneg _) (by positivity)

theorem weightedTaper_change (γ B T h s t : ℝ) (z : ℂ)
    (hzre : -γ/4 ≤ z.re) (hz : ‖z‖ ≤ B) (hT : 1≤T)
    (hh : 0 ≤ h) (hb : h*B ≤ 1) (hs : 0 ≤ s) (hst : s ≤ t) (hδ : t-s ≤ h) :
    ‖weightedTaper z T s - weightedTaper z T t‖ ≤ (2*B+1)*h * Real.exp ((γ/4)*t) := by
  have ht : 0 ≤ t := hs.trans hst
  have hTp : 0<T := by linarith
  have bnn : 0 ≤ B := (norm_nonneg z).trans hz
  have he : weightedTaper z T s - weightedTaper z T t =
      (taper T s:ℂ)*(baseWeight z s-baseWeight z t) +
      ((taper T s-taper T t:ℝ):ℂ)*baseWeight z t := by
    unfold weightedTaper
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (taper_mem T s hTp hs).1, Real.norm_eq_abs]
  calc
    _ ≤ 1*(2*B*h*Real.exp ((γ/4)*t)) + h*Real.exp ((γ/4)*t) := by
      exact add_le_add (mul_le_mul (taper_mem T s hTp hs).2
        (baseWeight_change γ B h s t z hzre hz hh hb hs hst hδ) (norm_nonneg _) zero_le_one)
        (mul_le_mul (taper_ordered_diff T s t h hT hst hδ)
        (baseWeight_norm γ z hzre t ht) (norm_nonneg _) hh)
    _ = _ := by ring

theorem correlation_cell (C : ℝ → E) (γ M Λ h s t : ℝ)
    (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hh : 0 ≤ h) (hh' : h≤1)
    (hs : 0 ≤ s) (hst : s≤t) (hδ : t-s≤h)
    (decay : ∀ x≥0, ‖C x‖ ≤ M*Real.exp (-γ*x))
    (lip : ∀ x≥0, ∀ y≥0, ‖C x-C y‖ ≤ Λ*|x-y|) :
    ‖C s-C t‖ ≤ Real.sqrt (Λ*(M*(Real.exp γ+1))) * Real.sqrt h * Real.exp (-(γ/2)*t) := by
  have ht : 0≤t := hs.trans hst
  have hdecS : ‖C s‖ ≤ M*Real.exp γ * Real.exp (-γ*t) := by
    refine (decay _ hs).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    nlinarith
  have hA : ‖C s-C t‖ ≤ Λ*h := by
    refine (lip s hs t ht).trans ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    gcongr
    linarith
  have hB : ‖C s-C t‖ ≤ M*(Real.exp γ+1)*Real.exp (-γ*t) := by
    calc
      _ ≤ ‖C s‖+‖C t‖ := norm_sub_le _ _
      _ ≤ M*Real.exp γ*Real.exp (-γ*t)+M*Real.exp (-γ*t) := add_le_add hdecS (decay _ ht)
      _ = _ := by ring
  have hnn : 0 ≤ Real.sqrt (Λ*(M*(Real.exp γ+1))) * Real.sqrt h *
      Real.exp (-(γ/2)*t) := by positivity
  have hsqa := mul_le_mul hA hB (norm_nonneg _) (by positivity)
  have he : (Real.sqrt (Λ*(M*(Real.exp γ+1))) * Real.sqrt h *
      Real.exp (-(γ/2)*t))^2 =
      Λ*(M*(Real.exp γ+1))*h*Real.exp (-γ*t) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hh,pow_two,← Real.exp_add]
    congr 2
    ring
  nlinarith [norm_nonneg (C s-C t)]

#print axioms weightedTaper_change
#print axioms correlation_cell
end MZBlockBias
