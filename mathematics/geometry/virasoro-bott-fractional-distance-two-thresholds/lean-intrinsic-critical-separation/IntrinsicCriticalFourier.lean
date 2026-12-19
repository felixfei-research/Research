import PeriodicFourier

open MeasureTheory AddCircle Filter Set
open scoped Topology

noncomputable section
namespace VirasoroCritical

abbrev PeriodicProfile := C(AddCircle (2*Real.pi),ℂ)
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem coefficient_norm_le_sup (f : PeriodicProfile) (k : ℤ) :
    ‖fourierCoeff f k‖ ≤ ‖f‖ := by
  unfold fourierCoeff
  have h := norm_integral_le_of_norm_le_const (μ := haarAddCircle (T := 2*Real.pi))
    (f := fun x : AddCircle (2*Real.pi) => fourier (-k) x • f x) (C := ‖f‖)
    (Eventually.of_forall fun x => by
      rw [norm_smul,show ‖fourier (-k) x‖=1 by simp,one_mul]
      exact ContinuousMap.norm_coe_le_norm f x)
  simpa using h

theorem three_jets_weighted_coefficient_bound (f f₁ f₂ f₃ : PeriodicProfile)
    (h₀ : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f y) (f₁ x) x)
    (h₁ : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f₁ y) (f₂ x) x)
    (h₂ : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f₂ y) (f₃ x) x)
    (k : ℤ) : |(k:ℝ)|^3 * ‖fourierCoeff f k‖ ≤ ‖f₃‖ := by
  have H := coefficient_norm_le_sup f₃ k
  rw [haar_fourier_periodic_derivative f₂ f₃ h₂ f₃.continuous,
    haar_fourier_periodic_derivative f₁ f₂ h₁ f₂.continuous,
    haar_fourier_periodic_derivative f f₁ h₀ f₁.continuous] at H
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast] at H
  convert H using 1
  ring

theorem critical_three_jet_majorant (f f₁ f₂ f₃ : PeriodicProfile)
    (h₀ : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f y) (f₁ x) x)
    (h₁ : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f₁ y) (f₂ x) x)
    (h₂ : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f₂ y) (f₃ x) x)
    {C D : ℝ} (hC : ‖f‖≤C) (hD : ‖f₃‖≤D) (k : ℤ) :
    (Real.sqrt (1+(k:ℝ)^2))^3 * ‖fourierCoeff f k‖^2 ≤
      (if k=0 then C^2 else 0) + 8*D^2*(|(k:ℝ)|^3)⁻¹ := by
  by_cases hk : k = 0
  · subst k
    simpa using pow_le_pow_left₀ (norm_nonneg _) ((coefficient_norm_le_sup f 0).trans hC) 2
  · let r : ℝ := |(k:ℝ)|
    have hk₁ : 1≤r := by
      have hpos : (0 : ℤ) < |k| := abs_pos.mpr hk
      have h : (1 : ℤ) ≤ |k| := by omega
      change (1:ℝ)≤|(k:ℝ)|
      rw [←Int.cast_abs]
      exact_mod_cast h
    have hr : 0<r := by linarith
    have hsq : Real.sqrt (1+(k:ℝ)^2) ≤ 2*r := by
      have hs := Real.sq_sqrt (show 0≤1+(k:ℝ)^2 by positivity)
      have ht : (k:ℝ)^2=r^2 := by simp [r]
      nlinarith [Real.sqrt_nonneg (1+(k:ℝ)^2),sq_nonneg (r-1)]
    have hz := (three_jets_weighted_coefficient_bound f f₁ f₂ f₃ h₀ h₁ h₂ k).trans hD
    change r^3 * ‖fourierCoeff f k‖ ≤ D at hz
    have hq : ‖fourierCoeff f k‖≤D/r^3 :=
      (le_div_iff₀ (pow_pos hr 3)).mpr (by rwa [mul_comm])
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
    rw [if_neg hk,zero_add]
    calc
      _ ≤ (2*r)^3*(D/r^3)^2 := mul_le_mul
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq _) h2 (sq_nonneg _) (by positivity)
      _ = _ := by change _ = 8*D^2*(r^3)⁻¹; field_simp [hr.ne']; ring

end VirasoroCritical
