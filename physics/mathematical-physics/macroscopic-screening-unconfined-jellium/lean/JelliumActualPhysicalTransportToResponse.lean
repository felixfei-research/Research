/-
Join the actual signed-background transport estimate to the physical
finite-field ground energy and the all-ground-state weak response.
The transport estimate concerns only the signed-background change,
not the externally applied field energy or its density response.
-/
import JelliumActualResponseLimits

open Set MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace JelliumGroundResponse

/-- The true unnormalized error in the surface-charge transport bound:
C (a R² + a^(3/2) R^(5/2)). -/
def rawTransportEnvelope (R C a : ℝ) : ℝ :=
  C*(a*R^2+(a*Real.sqrt a)*(R^2*Real.sqrt R))

theorem raw_transport_normalizes (R C a : ℝ) (hR : 0 < R) :
    rawTransportEnvelope R C a/R^3 = sheetEnvelope R C a := by
  have hz := (Real.sqrt_pos.2 hR).ne'
  have he : (R^2*Real.sqrt R)*Real.sqrt R = R^3 := by
    calc
      _ = R^2*(Real.sqrt R)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hR.le]; ring
  have hs : (R^2*Real.sqrt R)/R^3 = 1/Real.sqrt R :=
    (div_eq_div_iff (pow_ne_zero 3 hR.ne') hz).2 (by simpa only [one_mul] using he)
  have hr : R^2/R^3 = 1/R := by field_simp [hR.ne'] <;> ring
  calc
    _ = C*(a*(R^2/R^3)+(a*Real.sqrt a)*((R^2*Real.sqrt R)/R^3)) := by
      unfold rawTransportEnvelope
      ring
    _ = _ := by rw [hr,hs]; unfold sheetEnvelope; ring

section Physical
variable {Q : Type*} [AddCommGroup Q] [Module ℝ Q]

/-- The literal electrostatic input at the selected size: the shifted
charges generate the scaled physical probes, and the pairings are those
of their true weak gradients. This is not a screening assumption. -/
structure LiteralPairings (D : CoulombData Q) (b ρ τ : Q) (bMeasure : Measure Space)
    (R : ℝ) (F G : Space → ℝ) (A B : Space → Space) : Prop where
  hGradF : ActualWeakGradient F A
  hGradG : ActualWeakGradient G B
  hAA : Integrable (fun x => ⟪A x,A x⟫_ℝ)
  hAB : Integrable (fun x => ⟪A x,B x⟫_ℝ)
  hBB : Integrable (fun x => ⟪B x,B x⟫_ℝ)
  hρ : D.potential ρ = scaleProfile R F
  hτ : D.potential τ = scaleProfile R G
  hbρ : D.pairing b ρ = probe (scaleProfile R F) bMeasure
  hbτ : D.pairing b τ = probe (scaleProfile R G) bMeasure
  hρρ : D.pairing ρ ρ =
    dirichletPair (scaleGradient R A) (scaleGradient R A)/(4*Real.pi)
  hρτ : D.pairing ρ τ =
    dirichletPair (scaleGradient R A) (scaleGradient R B)/(4*Real.pi)
  hττ : D.pairing τ τ =
    dirichletPair (scaleGradient R B) (scaleGradient R B)/(4*Real.pi)

theorem literal_profile_scaled_weak_gradients (D : CoulombData Q) (b ρ τ : Q)
    (bMeasure : Measure Space) (R : ℝ) (hR : 0 < R)
    (F G : Space → ℝ) (A B : Space → Space)
    (H : LiteralPairings D b ρ τ bMeasure R F G A B) :
    ActualWeakGradient (scaleProfile R F) (scaleGradient R A) ∧
      ActualWeakGradient (scaleProfile R G) (scaleGradient R B) :=
  ⟨actual_weak_gradient_dilation R hR F A H.hGradF,
    actual_weak_gradient_dilation R hR G B H.hGradG⟩

theorem actual_physical_energy_bound_from_signed_transport {U : Type*} [Nonempty U]
    (D : CoulombData Q) (free : U → ℝ) (n : U → Measure Space)
    (b ρ τ : Q) (bMeasure : Measure Space)
    (R : ℝ) (hR : 0 < R) (F G : Space → ℝ) (A B : Space → Space)
    (H : LiteralPairings D b ρ τ bMeasure R F G A B) (t s C : ℝ)
    (hb : ∀ u, Integrable (D.potential b) (n u))
    (hF : ∀ u, Integrable (scaleProfile R F) (n u))
    (hG : ∀ u, Integrable (scaleProfile R G) (n u))
    (hB : BddBelow (range (fieldForm (signedForm D free n b) n
      (scaleProfile R F) (scaleProfile R G) t s)))
    (hTransport : |signedInf D free n (chargeShift b ρ τ t s)-signedInf D free n b| ≤
      rawTransportEnvelope R C (|t| + |s|)) :
    |centered (signedForm D free n b) n R F G bMeasure t s-conductorQuadratic A B t s| ≤
      sheetEnvelope R C (|t| + |s|) := by
  rw [actual_ground_energy_exact_conductor_remainder D free n b ρ τ bMeasure R hR
    F G A B t s H.hρ H.hτ H.hbρ H.hbτ H.hρρ H.hρτ H.hττ hb hF hG hB,
    abs_div,abs_of_pos (pow_pos hR 3)]
  exact (div_le_div_of_nonneg_right hTransport (pow_nonneg hR.le 3)).trans_eq
    (raw_transport_normalizes R C (|t| + |s|) hR)

/-- From the actual signed-background input in the original field window
to the response of any true minimizing electronic state, with the literal
mixed Dirichlet coefficient and the simultaneous R|t| scale. -/
theorem actual_physical_joint_density_from_signed_transport {U : Type*} [Nonempty U]
    (D : CoulombData Q) (free : U → ℝ) (n : U → Measure Space)
    (b ρ τ : Q) (bMeasure : Measure Space)
    (R : ℝ) (hR : 0 < R) (F G : Space → ℝ) (A B : Space → Space)
    (H : LiteralPairings D b ρ τ bMeasure R F G A B)
    (t C : ℝ) (ht : 0 < |t|) (hRt : 1 ≤ R* |t|) (hC : 0 ≤ C) (u : U)
    (hg : fieldForm (signedForm D free n b) n (scaleProfile R F) (scaleProfile R G) t 0 u =
      groundInf (signedForm D free n b) n (scaleProfile R F) (scaleProfile R G) t 0)
    (hb : ∀ u, Integrable (D.potential b) (n u))
    (hF : ∀ u, Integrable (scaleProfile R F) (n u))
    (hG : ∀ u, Integrable (scaleProfile R G) (n u))
    (hB : ∀ s, |s| ≤ |t| →
      BddBelow (range (fieldForm (signedForm D free n b) n
        (scaleProfile R F) (scaleProfile R G) t s)))
    (hTransport : ∀ s, |s| ≤ |t| →
      |signedInf D free n (chargeShift b ρ τ t s)-signedInf D free n b| ≤
        rawTransportEnvelope R C (|t| + |s|)) :
    |weakResponse R G (n u) bMeasure-conductorSlope A B t| ≤
      |t| * (|conductorCurvature B| + 4*C*(1+Real.sqrt 2))/fourthRoot (R* |t|) := by
  exact actual_joint_field_weak_screening (signedForm D free n b) n R hR F G bMeasure A B
    t C ht hRt hC u hg hB (fun s hs =>
      actual_physical_energy_bound_from_signed_transport D free n b ρ τ bMeasure
        R hR F G A B H t s C hb hF hG (hB s hs) (hTransport s hs))

/-- For the true compact bulk transport increment, subtract the two
signed-background energies directly, not two absolute error bounds. -/
theorem actual_physical_bulk_increment_from_signed_transport {U : Type*} [Nonempty U]
    (D : CoulombData Q) (free : U → ℝ) (n : U → Measure Space)
    (b ρ τ : Q) (bMeasure : Measure Space)
    (R : ℝ) (hR : 0 < R) (F G : Space → ℝ) (A B : Space → Space)
    (H : LiteralPairings D b ρ τ bMeasure R F G A B) (t s C : ℝ)
    (hb : ∀ u, Integrable (D.potential b) (n u))
    (hF : ∀ u, Integrable (scaleProfile R F) (n u))
    (hG : ∀ u, Integrable (scaleProfile R G) (n u))
    (hBs : BddBelow (range (fieldForm (signedForm D free n b) n
      (scaleProfile R F) (scaleProfile R G) t s)))
    (hB0 : BddBelow (range (fieldForm (signedForm D free n b) n
      (scaleProfile R F) (scaleProfile R G) t 0)))
    (hTransport : |signedInf D free n (chargeShift b ρ τ t s)-
      signedInf D free n (chargeShift b ρ τ t 0)| ≤ C* |s| * R^2) :
    |centered (signedForm D free n b) n R F G bMeasure t s -
       centered (signedForm D free n b) n R F G bMeasure t 0 +
         s*conductorSlope A B t+s^2*conductorCurvature B| ≤ C* |s|/R := by
  let Φ := centered (signedForm D free n b) n R F G bMeasure
  have hs := actual_ground_energy_exact_conductor_remainder D free n b ρ τ bMeasure R hR
    F G A B t s H.hρ H.hτ H.hbρ H.hbτ H.hρρ H.hρτ H.hττ hb hF hG hBs
  have h0 := actual_ground_energy_exact_conductor_remainder D free n b ρ τ bMeasure R hR
    F G A B t 0 H.hρ H.hτ H.hbρ H.hbτ H.hρρ H.hρτ H.hττ hb hF hG hB0
  have he : Φ t s - Φ t 0 + s*conductorSlope A B t+s^2*conductorCurvature B =
      (signedInf D free n (chargeShift b ρ τ t s)-
        signedInf D free n (chargeShift b ρ τ t 0))/R^3 := by
    calc
      _ = (Φ t s-conductorQuadratic A B t s)-(Φ t 0-conductorQuadratic A B t 0) := by
        linarith only [actual_mixed_dirichlet_secant A B t s]
      _ = _ := by
        dsimp only [Φ]
        rw [hs,h0,← sub_div]
        congr 1
        ring
  change |Φ t s - Φ t 0 + s*conductorSlope A B t+s^2*conductorCurvature B| ≤ _
  rw [he,abs_div,abs_of_pos (pow_pos hR 3)]
  exact (div_le_div_of_nonneg_right hTransport (pow_nonneg hR.le 3)).trans_eq (by
    field_simp [hR.ne'] <;> ring)

end Physical
end JelliumGroundResponse

#print axioms JelliumGroundResponse.actual_physical_energy_bound_from_signed_transport
#print axioms JelliumGroundResponse.actual_physical_joint_density_from_signed_transport
#print axioms JelliumGroundResponse.actual_physical_bulk_increment_from_signed_transport
