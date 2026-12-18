import MZBlockBiasPointDraft

open Set MeasureTheory Finset intervalIntegral
set_option maxHeartbeats 1500000
noncomputable section
namespace MZBlockBias

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def rationalTaper (z : ℂ) (T h : ℝ) (k : ℕ) : ℂ :=
  (taper T ((k:ℝ)*h):ℂ) * actualWeight z h k

def rationalModel (C : ℝ → E) (z : ℂ) (N : ℕ) (h : ℝ) : E :=
  ∑ k ∈ range N, h • ((rationalTaper z ((N:ℝ)*h) h k) • C ((k:ℝ)*h))

def cellConstant (M γ B Λ : ℝ) : ℝ :=
  (2/γ*B^2+B)*(M*Real.exp (5*γ/3)) +
    (2*B+1)*(M*Real.exp γ) + Real.sqrt (Λ*(M*(Real.exp γ+1)))

theorem actual_cell_error (C : ℝ → E) (M γ B Λ T h t : ℝ) (z : ℂ) (k : ℕ)
    (hM : 0≤M) (hγ : 0<γ) (hΛ : 0≤Λ) (hT : 1≤T) (hh : 0<h)
    (hh' : h≤1) (hsmall : h*B≤1) (hsmall' : γ*h/3 ≤ 1/4)
    (hz : ‖z‖≤B) (hzre : -γ/4≤z.re)
    (decay : ∀ x≥0, ‖C x‖≤M*Real.exp (-γ*x))
    (lip : ∀ x≥0, ∀ y≥0, ‖C x-C y‖ ≤ Λ*|x-y|)
    (ht : t∈Icc ((k:ℝ)*h) (((k+1:ℕ):ℝ)*h)) :
    ‖rationalTaper z T h k • C ((k:ℝ)*h)-taperedInput C z T t‖ ≤
      cellConstant M γ B Λ * Real.sqrt h * Real.exp (-(γ/6)*t) := by
  let s := (k:ℝ)*h
  have hs : 0≤s := by dsimp [s]; positivity
  have hst : s≤t := ht.1
  have ht' : 0≤t := hs.trans hst
  have hδ : t-s≤h := by have h₀ := ht.2; simp only [s, Nat.cast_add,Nat.cast_one] at *; linarith
  have hTp : 0<T := by linarith
  have hB : 0≤B := (norm_nonneg z).trans hz
  have hsqh : h ≤ Real.sqrt h := by
    have ht1 := Real.sq_sqrt hh.le
    nlinarith [Real.sqrt_nonneg h]
  have hdecS : ‖C s‖ ≤ M*Real.exp γ * Real.exp (-γ*t) := by
    refine (decay _ hs).trans ?_
    rw [mul_assoc,← Real.exp_add]
    gcongr
    nlinarith
  have hscale : ‖(h:ℂ)*z‖ ≤ h*B := by
    rw [norm_mul, Complex.norm_real,Real.norm_of_nonneg hh.le]
    gcongr
  have hpow : Complex.exp (-((h:ℂ)*z))^k = baseWeight z s := by
    rw [← Complex.exp_nat_mul]
    unfold baseWeight
    congr 1
    push_cast
    simp only [s, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have hrat : ‖actualWeight z h k - baseWeight z s‖ ≤
      h*(B^2*t+B)*Real.exp ((γ/3)*t+2*γ/3) := by
    unfold actualWeight
    rw [← hpow]
    refine (rational_weight_bias ((h:ℂ)*z) (γ*h/3) (by positivity) hsmall' ?_
      (hscale.trans hsmall) k).trans ?_
    · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      nlinarith
    · calc
        _ ≤ ((k:ℝ)*(h*B)^2+h*B)*Real.exp (γ*h/3*((k:ℝ)+2)) := by gcongr
        _ = h*(B^2*s+B)*Real.exp ((γ/3)*s+2*γ*h/3) := by
          have ee : γ*h/3*((k:ℝ)+2)=(γ/3)*s+2*γ*h/3 := by dsimp [s]; ring
          rw [ee]; congr 1; dsimp [s]; ring
        _ ≤ _ := by
          apply mul_le_mul
          · gcongr
          · apply Real.exp_le_exp.mpr
            nlinarith
          · positivity
          · positivity
  have hta : ‖rationalTaper z T h k - weightedTaper z T s‖ ≤
      h*(B^2*t+B)*Real.exp ((γ/3)*t+2*γ/3) := by
    unfold rationalTaper weightedTaper
    change ‖(taper T s:ℂ)*actualWeight z h k-(taper T s:ℂ)*baseWeight z s‖≤_
    rw [← mul_sub, norm_mul,Complex.norm_real,Real.norm_of_nonneg (taper_mem T s hTp hs).1]
    exact (mul_le_mul_of_nonneg_right (taper_mem T s hTp hs).2 (norm_nonneg _)).trans
      (by simpa using hrat)
  have htlin : t≤(2/γ)*Real.exp ((γ/2)*t) := by
    have he := Real.pow_div_factorial_le_exp ((γ/2)*t) (by positivity) 1
    norm_num at he
    have he' : γ*t≤2*Real.exp ((γ/2)*t) := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    nlinarith
  have hvar : B^2*t+B ≤ (2/γ*B^2+B)*Real.exp ((γ/2)*t) := by
    have he : 1≤Real.exp ((γ/2)*t) := Real.one_le_exp (by positivity)
    calc
      _ ≤ B^2*((2/γ)*Real.exp ((γ/2)*t))+B*Real.exp ((γ/2)*t) := by
        exact add_le_add (mul_le_mul_of_nonneg_left htlin (by positivity))
          (by simpa using mul_le_mul_of_nonneg_left he hB)
      _ = _ := by ring
  have hfirst : ‖(rationalTaper z T h k-weightedTaper z T s) • C s‖ ≤
      ((2/γ*B^2+B)*(M*Real.exp (5*γ/3)))*Real.sqrt h*Real.exp (-(γ/6)*t) := by
    rw [norm_smul]
    calc
      _ ≤ h*(B^2*t+B)*Real.exp ((γ/3)*t+2*γ/3) * (M*Real.exp γ*Real.exp (-γ*t)) := by
        exact mul_le_mul hta hdecS (norm_nonneg _) (by positivity)
      _ ≤ Real.sqrt h*((2/γ*B^2+B)*Real.exp ((γ/2)*t))*Real.exp ((γ/3)*t+2*γ/3) *
          (M*Real.exp γ*Real.exp (-γ*t)) := by gcongr
      _ = _ := by
        have he : Real.exp ((γ/2)*t)*Real.exp ((γ/3)*t+2*γ/3)*Real.exp γ*Real.exp (-γ*t) =
            Real.exp (5*γ/3)*Real.exp (-(γ/6)*t) := by
          simp only [← Real.exp_add]; congr 1; ring
        calc
          _ = (2/γ*B^2+B)*M*Real.sqrt h*
              (Real.exp ((γ/2)*t)*Real.exp ((γ/3)*t+2*γ/3)*Real.exp γ*Real.exp (-γ*t)) := by ring
          _ = _ := by rw [he]; ring
  have hmid : ‖(weightedTaper z T s-weightedTaper z T t) • C s‖ ≤
      ((2*B+1)*(M*Real.exp γ))*Real.sqrt h*Real.exp (-(γ/6)*t) := by
    rw [norm_smul]
    calc
      _ ≤ (2*B+1)*h*Real.exp ((γ/4)*t)*(M*Real.exp γ*Real.exp (-γ*t)) := by
        exact mul_le_mul (weightedTaper_change γ B T h s t z hzre hz hT hh.le hsmall hs hst hδ)
          hdecS (norm_nonneg _) (by positivity)
      _ = ((2*B+1)*(M*Real.exp γ))*h*Real.exp (-(3*γ/4)*t) := by
        have he : Real.exp ((γ/4)*t)*Real.exp (-γ*t)=Real.exp (-(3*γ/4)*t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← he]; ring
      _ ≤ _ := by
        have hex : Real.exp (-(3*γ/4)*t) ≤ Real.exp (-(γ/6)*t) :=
          Real.exp_le_exp.mpr (by nlinarith)
        gcongr
  have hw : ‖weightedTaper z T t‖ ≤ Real.exp ((γ/4)*t) := by
    unfold weightedTaper
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (taper_mem T t hTp ht').1]
    exact (mul_le_mul_of_nonneg_right (taper_mem T t hTp ht').2 (norm_nonneg _)).trans
      (by simpa using baseWeight_norm γ z hzre t ht')
  have hlast : ‖weightedTaper z T t • (C s-C t)‖ ≤
      Real.sqrt (Λ*(M*(Real.exp γ+1)))*Real.sqrt h*Real.exp (-(γ/6)*t) := by
    rw [norm_smul]
    calc
      _ ≤ Real.exp ((γ/4)*t)*(Real.sqrt (Λ*(M*(Real.exp γ+1)))*Real.sqrt h*
          Real.exp (-(γ/2)*t)) :=
        mul_le_mul hw (correlation_cell C γ M Λ h s t hγ.le hM hΛ hh.le hh' hs hst hδ decay lip)
          (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.sqrt (Λ*(M*(Real.exp γ+1)))*Real.sqrt h*Real.exp (-(γ/4)*t) := by
        have he : Real.exp ((γ/4)*t)*Real.exp (-(γ/2)*t)=Real.exp (-(γ/4)*t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← he]; ring
      _ ≤ _ := by
        have hex : Real.exp (-(γ/4)*t) ≤ Real.exp (-(γ/6)*t) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul_of_nonneg_left hex (by positivity)
  have he : rationalTaper z T h k • C s-taperedInput C z T t =
      (rationalTaper z T h k-weightedTaper z T s) • C s +
      (weightedTaper z T s-weightedTaper z T t) • C s +
      weightedTaper z T t • (C s-C t) := by
    unfold taperedInput laplaceInput
    rw [smul_smul]
    change _ - weightedTaper z T t • C t = _
    simp only [sub_smul,smul_sub]
    abel
  change ‖rationalTaper z T h k • C s-taperedInput C z T t‖≤_
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
  exact (add_le_add (add_le_add hfirst hmid) hlast).trans_eq (by unfold cellConstant; ring)

#print axioms actual_cell_error
end MZBlockBias
