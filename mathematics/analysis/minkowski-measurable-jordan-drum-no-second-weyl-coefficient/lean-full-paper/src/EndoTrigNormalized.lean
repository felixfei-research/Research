import EndoTrigIntegral
open Real MeasureTheory Set
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

def endoCosNorm (a : ℝ) (n : ℕ) : ℝ := if n=0 then Real.sqrt a else Real.sqrt (a/2)
def endoSinNorm (a : ℝ) : ℝ := Real.sqrt (a/2)
def endoCos (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (endoCosNorm a n)⁻¹ * Real.cos (endoFrequency a n*x)
def endoSin (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (endoSinNorm a)⁻¹ * Real.sin (endoFrequency a (Int.ofNat (n+1))*x)

theorem endo_cosNorm_pos {a : ℝ} (ha : 0<a) (n : ℕ) : 0<endoCosNorm a n := by
  unfold endoCosNorm
  split <;> positivity
theorem endo_sinNorm_pos {a : ℝ} (ha : 0<a) : 0<endoSinNorm a := by
  unfold endoSinNorm
  positivity

theorem endo_cos_raw_orthogonal {a : ℝ} (ha : 0<a) (m n : ℕ) :
    (∫ x in (0:ℝ)..a, Real.cos (endoFrequency a m*x)*Real.cos (endoFrequency a n*x)) =
      if m=n then if n=0 then a else a/2 else 0 := by
  rw [endo_cos_mul_integral ha]
  by_cases hmn : m=n
  · subst m
    by_cases hn : n=0
    · subst n; simp
    · have hn' : (n:ℤ)+(n:ℤ)≠0 := by omega
      simp [hn,hn']
  · have h1 : (m:ℤ)+(n:ℤ)≠0 := by omega
    have h2 : (m:ℤ)-(n:ℤ)≠0 := by omega
    simp [hmn,h1,h2]

theorem endo_sin_raw_orthogonal {a : ℝ} (ha : 0<a) (m n : ℕ) :
    (∫ x in (0:ℝ)..a, Real.sin (endoFrequency a (Int.ofNat (m+1))*x)*
       Real.sin (endoFrequency a (Int.ofNat (n+1))*x)) =
      if m=n then a/2 else 0 := by
  rw [endo_sin_mul_integral ha]
  change ((if ((m:ℤ)+1)-((n:ℤ)+1)=0 then a else 0) - (if ((m:ℤ)+1)+((n:ℤ)+1)=0 then a else 0))/2 = _
  have h1 : ((m:ℤ)+1)+((n:ℤ)+1)≠0 := by omega
  rw [if_neg h1]
  by_cases hmn : m=n
  · subst m
    simp
  · have h2 : ((m:ℤ)+1)-((n:ℤ)+1)≠0 := by omega
    rw [if_neg h2,if_neg hmn]
    ring

theorem endo_cos_orthogonal {a : ℝ} (ha : 0<a) (m n : ℕ) :
    (∫ x in (0:ℝ)..a, endoCos a m x*endoCos a n x) = if m=n then 1 else 0 := by
  unfold endoCos
  simp_rw [show ∀ x : ℝ, ((endoCosNorm a m)⁻¹*Real.cos (endoFrequency a m*x))*
      ((endoCosNorm a n)⁻¹*Real.cos (endoFrequency a n*x)) =
      ((endoCosNorm a m)⁻¹*(endoCosNorm a n)⁻¹)*(Real.cos (endoFrequency a m*x)*Real.cos (endoFrequency a n*x))
      by intro x; ring]
  rw [intervalIntegral.integral_const_mul, endo_cos_raw_orthogonal ha]
  by_cases hmn : m=n
  · subst m
    simp only [if_true]
    have hS : (endoCosNorm a n)^2 = if n=0 then a else a/2 := by
      unfold endoCosNorm; split <;> rw [Real.sq_sqrt] <;> positivity
    rw [←hS]
    field_simp [(endo_cosNorm_pos ha n).ne']
  · simp [hmn]

theorem endo_sin_orthogonal {a : ℝ} (ha : 0<a) (m n : ℕ) :
    (∫ x in (0:ℝ)..a, endoSin a m x*endoSin a n x) = if m=n then 1 else 0 := by
  unfold endoSin
  simp_rw [show ∀ x : ℝ, ((endoSinNorm a)⁻¹*Real.sin (endoFrequency a (Int.ofNat (m+1))*x))*
      ((endoSinNorm a)⁻¹*Real.sin (endoFrequency a (Int.ofNat (n+1))*x)) =
      ((endoSinNorm a)⁻¹*(endoSinNorm a)⁻¹)*(Real.sin (endoFrequency a (Int.ofNat (m+1))*x)*
        Real.sin (endoFrequency a (Int.ofNat (n+1))*x)) by intro x; ring]
  rw [intervalIntegral.integral_const_mul, endo_sin_raw_orthogonal ha]
  by_cases hmn : m=n
  · subst m
    simp only [if_true]
    have hS : (endoSinNorm a)^2 = a/2 := Real.sq_sqrt (by positivity)
    rw [←hS]
    field_simp [(endo_sinNorm_pos ha).ne']
  · simp [hmn]
#print axioms endo_cos_orthogonal
#print axioms endo_sin_orthogonal
end EndoConnected
