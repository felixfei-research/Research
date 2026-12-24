/-
Exact Coulomb screening normalization in physical three-dimensional Haar
measure. A and B are representatives of the actual weak gradient fields.
The Poisson/Coulomb pairing identities are kept separate from this proof.
-/
import JelliumActualWeakGradientDilation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace JelliumGroundResponse

def dirichletPair (A B : Space → Space) : ℝ := ∫ x, ⟪A x, B x⟫_ℝ

def dirichletPolynomial (A B : Space → Space) (t s : ℝ) : ℝ :=
  t^2 * dirichletPair A A + 2*t*s*dirichletPair A B + s^2*dirichletPair B B

def conductorQuadratic (A B : Space → Space) (t s : ℝ) : ℝ :=
  -dirichletPolynomial A B t s / (8*Real.pi)
def conductorSlope (A B : Space → Space) (t : ℝ) : ℝ :=
  t * dirichletPair A B / (4*Real.pi)
def conductorCurvature (B : Space → Space) : ℝ := dirichletPair B B / (8*Real.pi)

theorem dirichlet_pair_symm (A B : Space → Space) :
    dirichletPair B A = dirichletPair A B := by
  unfold dirichletPair
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm (A x) (B x))

theorem actual_dirichlet_dilation (R : ℝ) (hR : 0 ≤ R) (A B : Space → Space) :
    dirichletPair (scaleGradient R A) (scaleGradient R B) =
      R^3 * dirichletPair A B := by
  have hDim : Module.finrank ℝ Space = 3 := by simp [Space]
  unfold dirichletPair scaleGradient
  simpa only [hDim, smul_eq_mul] using
    (Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space)
      (fun x : Space => ⟪A x, B x⟫_ℝ) hR)

theorem actual_mixed_dirichlet_integral (A B : Space → Space) (t s : ℝ)
    (hAA : Integrable (fun x => ⟪A x,A x⟫_ℝ))
    (hAB : Integrable (fun x => ⟪A x,B x⟫_ℝ))
    (hBB : Integrable (fun x => ⟪B x,B x⟫_ℝ)) :
    dirichletPair (fun x => t • A x + s • B x) (fun x => t • A x + s • B x) =
      dirichletPolynomial A B t s := by
  have hp (x : Space) : ⟪t • A x + s • B x,t • A x + s • B x⟫_ℝ =
        t^2*⟪A x,A x⟫_ℝ + (2*t*s)*⟪A x,B x⟫_ℝ + s^2*⟪B x,B x⟫_ℝ := by
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (A x) (B x)]
    ring
  unfold dirichletPair dirichletPolynomial
  simp_rw [hp]
  have h1 := integral_add ((hAA.const_mul (t^2)).add (hAB.const_mul (2*t*s))) (hBB.const_mul (s^2))
  have h2 := integral_add (hAA.const_mul (t^2)) (hAB.const_mul (2*t*s))
  simp only [Pi.add_apply] at h1 h2
  rw [h1, h2]
  simp only [integral_const_mul, dirichletPair]

theorem actual_mixed_dirichlet_secant (A B : Space → Space) (t s : ℝ) :
    conductorQuadratic A B t s - conductorQuadratic A B t 0 =
      -s * conductorSlope A B t - s^2 * conductorCurvature B := by
  unfold conductorQuadratic dirichletPolynomial conductorSlope conductorCurvature
  field_simp [Real.pi_ne_zero] <;> ring

theorem actual_single_profile_centered_coefficient (A B : Space → Space) (t : ℝ) :
    conductorQuadratic A B t 0 + conductorQuadratic A B (-t) 0 =
      -t^2 * (dirichletPair A A / (4*Real.pi)) := by
  unfold conductorQuadratic dirichletPolynomial
  field_simp [Real.pi_ne_zero] <;> ring

section PhysicalEnergy
variable {Q : Type*} [AddCommGroup Q] [Module ℝ Q]
variable {U : Type*} [Nonempty U]

/-- Once the physical Poisson and Coulomb-pairing data are supplied, the
only remainder is the change of the signed-background ground infimum. -/
theorem actual_ground_energy_exact_conductor_remainder
    (D : CoulombData Q) (free : U → ℝ) (n : U → Measure Space)
    (b ρ τ : Q) (bMeasure : Measure Space)
    (R : ℝ) (hR : 0 < R) (F G : Space → ℝ) (A B : Space → Space) (t s : ℝ)
    (hρ : D.potential ρ = scaleProfile R F) (hτ : D.potential τ = scaleProfile R G)
    (hbρ : D.pairing b ρ = probe (scaleProfile R F) bMeasure)
    (hbτ : D.pairing b τ = probe (scaleProfile R G) bMeasure)
    (hρρ : D.pairing ρ ρ =
      dirichletPair (scaleGradient R A) (scaleGradient R A) / (4*Real.pi))
    (hρτ : D.pairing ρ τ =
      dirichletPair (scaleGradient R A) (scaleGradient R B) / (4*Real.pi))
    (hττ : D.pairing τ τ =
      dirichletPair (scaleGradient R B) (scaleGradient R B) / (4*Real.pi))
    (hb : ∀ u, Integrable (D.potential b) (n u))
    (hF : ∀ u, Integrable (scaleProfile R F) (n u))
    (hG : ∀ u, Integrable (scaleProfile R G) (n u))
    (hB : BddBelow (range (fieldForm (signedForm D free n b) n
      (scaleProfile R F) (scaleProfile R G) t s))) :
    centered (signedForm D free n b) n R F G bMeasure t s - conductorQuadratic A B t s =
      (signedInf D free n (chargeShift b ρ τ t s) - signedInf D free n b)/R^3 := by
  have hShift := actual_signed_shift_infimum D free n b ρ τ (scaleProfile R F)
    (scaleProfile R G) hρ hτ t s hb hF hG hB
  have hZero : groundInf (signedForm D free n b) n (scaleProfile R F) (scaleProfile R G) 0 0 =
      signedInf D free n b := by
    unfold groundInf signedInf
    have he : fieldForm (signedForm D free n b) n (scaleProfile R F) (scaleProfile R G) 0 0 =
        signedForm D free n b := by
      funext u
      simp only [fieldForm, zero_mul, sub_zero]
    rw [he]
  have hSelf : selfEnergy D (chargeShift b ρ τ t s) =
      selfEnergy D b + t * probe (scaleProfile R F) bMeasure +
        s * probe (scaleProfile R G) bMeasure +
          R^3 * (dirichletPolynomial A B t s / (8*Real.pi)) := by
    have h := signed_coulomb_self_expansion D b ρ τ t s
    rw [hbρ,hbτ,hρρ,hρτ,hττ,actual_dirichlet_dilation R hR.le A A,
      actual_dirichlet_dilation R hR.le A B,actual_dirichlet_dilation R hR.le B B] at h
    unfold dirichletPolynomial
    calc
      _ = selfEnergy D b + (selfEnergy D (chargeShift b ρ τ t s) - selfEnergy D b) := by ring
      _ = _ := by rw [h]; field_simp [Real.pi_ne_zero] <;> ring
  unfold centered conductorQuadratic
  dsimp only
  rw [hShift,hZero,hSelf]
  field_simp [hR.ne',Real.pi_ne_zero] <;> ring

end PhysicalEnergy
end JelliumGroundResponse

#print axioms JelliumGroundResponse.actual_mixed_dirichlet_integral
#print axioms JelliumGroundResponse.actual_ground_energy_exact_conductor_remainder
