import CapLink
import CapAbsoluteLog
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace SphericalCap

def realBeta (u v : ℝ) : ℝ := ∫ x in Ioo (0:ℝ) 1, x^(u-1) * (1-x)^(v-1)

theorem realBeta_eq_gamma (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    realBeta u v = Gamma u * Gamma v / Gamma (u+v) := by
  apply Complex.ofReal_injective
  have h := Complex.betaIntegral_eq_Gamma_mul_div (u:ℂ) (v:ℂ) (by simpa) (by simpa)
  simp only [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
    Complex.ofReal_add]
  rw [← h]
  unfold realBeta Complex.betaIntegral
  rw [← integral_complex_ofReal, intervalIntegral.integral_of_le zero_le_one]
  rw [integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  simp only [Complex.ofReal_mul]
  rw [Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  push_cast
  rfl

theorem scaled_weight_beta (n c : ℕ) (hn : 0 < n) (f : ℝ → ℝ) :
    (∫ x in Ioi (0:ℝ), scaledBeta c n x * f x) =
      n * ∫ y in Ioo (0:ℝ) 1, (1-y)^(n-c)*f ((n:ℝ)*y) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let g (x : ℝ) := (1-x/n)^(n-c)*f x
  have he : (fun x : ℝ => scaledBeta c n x * f x) =
      (Ioc (0:ℝ) (n:ℝ)).indicator g := by
    funext x
    by_cases h : x ∈ Ioc (0:ℝ) (n:ℝ) <;> simp [scaledBeta, g, h]
  rw [he, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self, integral_Ioc_eq_integral_Ioo]
  have hset : (fun y : ℝ => (n:ℝ)*y) '' Ioo 0 1 = Ioo (0:ℝ) (n:ℝ) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨mul_pos hn' hy.1, by simpa using mul_lt_mul_of_pos_left hy.2 hn'⟩
    · intro hx
      refine ⟨x/n, ⟨div_pos hx.1 hn', (div_lt_one hn').2 hx.2⟩, ?_⟩
      field_simp
  rw [← hset, integral_image_eq_integral_abs_deriv_smul (f' := fun _ => (n:ℝ))
    measurableSet_Ioo (fun y _ => by simpa using ((hasDerivAt_id y).const_mul (n:ℝ)).hasDerivWithinAt)
    (fun y _ z _ hh => mul_left_cancel₀ hn'.ne' hh), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y _
  simp [g, abs_of_pos hn', hn'.ne', mul_div_cancel_left₀]

def baseScaled (n j : ℕ) : ℝ :=
  ∫ x in Ioi (0:ℝ), tilted (j+1) n (j:ℝ) x

def capScaled (n j : ℕ) (a : ℝ) : ℝ :=
  ∫ x in Ioi (0:ℝ), scaledBeta (j+1) n x * cappedWeight j a x

def capBetaMoment (n j : ℕ) (a : ℝ) : ℝ :=
  (∫ x in Ioo (0:ℝ) 1, betaKernel n j x * cap n a x) /
    realBeta ((j:ℝ)+1) (n-j:ℕ)

theorem tilted_scaled_beta (n c : ℕ) (q : ℝ) (hn : 0 < n) :
    (∫ x in Ioi (0:ℝ), tilted c n q x) =
      (n:ℝ) ^ (q+1) * realBeta (q+1) ((n-c:ℕ)+1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold tilted realBeta
  rw [scaled_weight_beta n c hn (fun x => x^q), rpow_add hn', rpow_one,
    mul_comm ((n:ℝ)^q), mul_assoc]
  simp only [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  dsimp only
  rw [Real.mul_rpow hn'.le hy.1.le, show q+1-1=q by ring,
    show ((n-c:ℕ):ℝ)+1-1 = ((n-c:ℕ):ℝ) by ring, rpow_natCast]
  ring

theorem capBetaMoment_scaled (n j : ℕ) (a : ℝ) (hj : j < n) :
    capBetaMoment n j a = (n:ℝ)^a * (capScaled n j a / baseScaled n j) := by
  have hn : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : n-(j+1)+1 = n-j := by omega
  have hB : baseScaled n j = (n:ℝ)^((j:ℝ)+1)*realBeta ((j:ℝ)+1) (n-j:ℕ) := by
    unfold baseScaled
    rw [tilted_scaled_beta n (j+1) (j:ℝ) hn, ← Nat.cast_succ, ← Nat.cast_succ]
    exact congrArg (fun k : ℕ => (n:ℝ)^((j.succ:ℕ):ℝ)*realBeta (j.succ:ℕ) (k:ℝ)) he
  have hCap : capScaled n j a = (n:ℝ)^((j:ℝ)+1-a) *
      ∫ x in Ioo (0:ℝ) 1, betaKernel n j x * cap n a x := by
    unfold capScaled
    rw [scaled_weight_beta n (j+1) hn (cappedWeight j a)]
    rw [show (j:ℝ)+1-a = 1+((j:ℝ)+(-a)) by ring, rpow_add hn', rpow_add hn',
      rpow_one, rpow_natCast, mul_assoc]
    simp only [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hmax : max 1 ((n:ℝ)*x) = (n:ℝ)*max x ((n:ℝ)⁻¹) := by
      rw [mul_max_of_nonneg _ _ hn'.le, mul_inv_cancel₀ hn'.ne', max_comm]
    unfold cappedWeight betaKernel cap
    dsimp only
    rw [hmax, Real.mul_rpow hn'.le (hx.1.le.trans (le_max_left _ _)), mul_pow,
      show n-(j+1) = n-j-1 by omega]
    ring
  have hpow : (n:ℝ)^((j:ℝ)+1-a) = (n:ℝ)^((j:ℝ)+1) / (n:ℝ)^a :=
    rpow_sub hn' _ _
  rw [hCap, hB, hpow, capBetaMoment]
  field_simp [(rpow_pos_of_pos hn' a).ne', (rpow_pos_of_pos hn' ((j:ℝ)+1)).ne']
  <;> ring

#print axioms realBeta_eq_gamma
#print axioms scaled_weight_beta
#print axioms capBetaMoment_scaled
end SphericalCap
