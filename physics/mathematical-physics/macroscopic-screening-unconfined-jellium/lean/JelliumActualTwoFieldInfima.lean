/-
Actual two-field ground infima and the variational trial line in the
macroscopic jellium screening law. The admissible electronic state type
is unchanged under both fields, including degenerate ground spaces.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

open Set MeasureTheory

noncomputable section
namespace JelliumGroundResponse

abbrev Space := EuclideanSpace ℝ (Fin 3)

def scaleProfile (R : ℝ) (F : Space → ℝ) (x : Space) : ℝ := R * F (R⁻¹ • x)
def probe (F : Space → ℝ) (μ : Measure Space) : ℝ := ∫ x, F x ∂μ

def fieldForm {U : Type*} (q : U → ℝ) (n : U → Measure Space)
    (F G : Space → ℝ) (t s : ℝ) (u : U) : ℝ :=
  q u - t * probe F (n u) - s * probe G (n u)

def groundInf {U : Type*} (q : U → ℝ) (n : U → Measure Space)
    (F G : Space → ℝ) (t s : ℝ) : ℝ :=
  sInf (range (fieldForm q n F G t s))

def centered {U : Type*} (q : U → ℝ) (n : U → Measure Space)
    (R : ℝ) (F G : Space → ℝ) (b : Measure Space) (t s : ℝ) : ℝ :=
  let Fr := scaleProfile R F
  let Gr := scaleProfile R G
  (groundInf q n Fr Gr t s - groundInf q n Fr Gr 0 0 +
       t * probe Fr b + s * probe Gr b) / R^3

def weakResponse (R : ℝ) (G : Space → ℝ) (n b : Measure Space) : ℝ :=
  (probe (scaleProfile R G) n - probe (scaleProfile R G) b) / R^3

theorem actual_ground_inf_trial {U : Type*} (q : U → ℝ)
    (n : U → Measure Space) (R : ℝ) (hR : 0 < R) (F G : Space → ℝ)
    (b : Measure Space) (t s : ℝ) (u : U)
    (hg : fieldForm q n (scaleProfile R F) (scaleProfile R G) t 0 u =
      groundInf q n (scaleProfile R F) (scaleProfile R G) t 0)
    (hB : BddBelow (range (fieldForm q n (scaleProfile R F) (scaleProfile R G) t s))) :
    centered q n R F G b t s ≤ centered q n R F G b t 0 -
      s * weakResponse R G (n u) b := by
  have hTrial : groundInf q n (scaleProfile R F) (scaleProfile R G) t s ≤
      fieldForm q n (scaleProfile R F) (scaleProfile R G) t s u :=
    csInf_le hB ⟨u,rfl⟩
  have he : fieldForm q n (scaleProfile R F) (scaleProfile R G) t s u =
      fieldForm q n (scaleProfile R F) (scaleProfile R G) t 0 u -
        s * probe (scaleProfile R G) (n u) := by
    simp only [fieldForm, zero_mul, sub_zero]
  rw [he,hg] at hTrial
  unfold centered weakResponse
  dsimp only
  rw [← mul_div_assoc, ← sub_div]
  exact (div_le_div_iff_of_pos_right (pow_pos hR 3)).2 (by linarith)

theorem sInf_range_translate {U : Type*} [Nonempty U] (f : U → ℝ)
    (hB : BddBelow (range f)) (a : ℝ) :
    sInf (range (fun u => f u + a)) = sInf (range f) + a := by
  have hBa : BddBelow (range (fun u => f u + a)) := by
    obtain ⟨b,hb⟩ := hB
    refine ⟨b+a, ?_⟩
    rintro _ ⟨u,rfl⟩
    exact add_le_add_right (hb (show f u ∈ range f from ⟨u,rfl⟩)) a
  apply le_antisymm
  · have hL : sInf (range (fun u => f u+a)) - a ≤ sInf (range f) := by
      apply le_csInf (range_nonempty f)
      rintro _ ⟨u,rfl⟩
      have h := csInf_le hBa (show f u + a ∈ range (fun v => f v+a) from ⟨u,rfl⟩)
      linarith
    linarith
  · apply le_csInf (range_nonempty (fun u => f u+a))
    rintro _ ⟨u,rfl⟩
    exact add_le_add_right (csInf_le hB ⟨u,rfl⟩) a

section SignedBackground
variable {Q : Type*} [AddCommGroup Q] [Module ℝ Q]

/-- At this physical interface these are the potential and electrostatic
pairing of the admissible signed charges, including the boundary sheet. -/
structure CoulombData (Q : Type*) [AddCommGroup Q] [Module ℝ Q] where
  potential : Q →ₗ[ℝ] (Space → ℝ)
  pairing : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ
  symmetric : ∀ a b, pairing a b = pairing b a

def selfEnergy (D : CoulombData Q) (b : Q) : ℝ := (1/2 : ℝ) * D.pairing b b
def chargeShift (b ρ τ : Q) (t s : ℝ) : Q := b + t • ρ + s • τ

def signedForm {U : Type*} (D : CoulombData Q) (free : U → ℝ)
    (n : U → Measure Space) (b : Q) (u : U) : ℝ :=
  free u - probe (D.potential b) (n u) + selfEnergy D b

def signedInf {U : Type*} (D : CoulombData Q) (free : U → ℝ)
    (n : U → Measure Space) (b : Q) : ℝ :=
  sInf (range (signedForm D free n b))

theorem signed_coulomb_self_expansion (D : CoulombData Q) (b ρ τ : Q) (t s : ℝ) :
    selfEnergy D (chargeShift b ρ τ t s) - selfEnergy D b =
      t * D.pairing b ρ + s * D.pairing b τ +
        (1/2 : ℝ) * (t^2 * D.pairing ρ ρ + 2*t*s*D.pairing ρ τ + s^2*D.pairing τ τ) := by
  simp only [selfEnergy, chargeShift, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [D.symmetric ρ b, D.symmetric τ b, D.symmetric τ ρ]
  ring

theorem actual_signed_shift_form {U : Type*} (D : CoulombData Q) (free : U → ℝ)
    (n : U → Measure Space) (b ρ τ : Q) (F G : Space → ℝ)
    (hρ : D.potential ρ = F) (hτ : D.potential τ = G) (u : U)
    (hb : Integrable (D.potential b) (n u)) (hF : Integrable F (n u))
    (hG : Integrable G (n u)) (t s : ℝ) :
    signedForm D free n (chargeShift b ρ τ t s) u =
      fieldForm (signedForm D free n b) n F G t s u +
        (selfEnergy D (chargeShift b ρ τ t s) - selfEnergy D b) := by
  have hv : D.potential (chargeShift b ρ τ t s) =
      D.potential b + t • F + s • G := by
    simp only [chargeShift,map_add,map_smul,hρ,hτ]
  have hp : probe (D.potential (chargeShift b ρ τ t s)) (n u) =
      probe (D.potential b) (n u) + t * probe F (n u) + s * probe G (n u) := by
    rw [hv]
    unfold probe
    change (∫ x, D.potential b x + t * F x + s * G x ∂(n u)) = _
    have h1 := integral_add (hb.add (hF.const_mul t)) (hG.const_mul s)
    have h2 := integral_add hb (hF.const_mul t)
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const_mul]
  unfold signedForm fieldForm
  rw [hp]
  ring

/-- Exact completion at the actual ground infimum and same form-state
domain. Neither differentiability nor uniqueness is used. -/
theorem actual_signed_shift_infimum {U : Type*} [Nonempty U]
    (D : CoulombData Q) (free : U → ℝ) (n : U → Measure Space)
    (b ρ τ : Q) (F G : Space → ℝ)
    (hρ : D.potential ρ = F) (hτ : D.potential τ = G) (t s : ℝ)
    (hb : ∀ u, Integrable (D.potential b) (n u)) (hF : ∀ u, Integrable F (n u))
    (hG : ∀ u, Integrable G (n u))
    (hB : BddBelow (range (fieldForm (signedForm D free n b) n F G t s))) :
    groundInf (signedForm D free n b) n F G t s =
      signedInf D free n (chargeShift b ρ τ t s) + selfEnergy D b -
        selfEnergy D (chargeShift b ρ τ t s) := by
  have hEq : signedForm D free n (chargeShift b ρ τ t s) =
      fun u => fieldForm (signedForm D free n b) n F G t s u +
        (selfEnergy D (chargeShift b ρ τ t s) - selfEnergy D b) :=
    funext fun u => actual_signed_shift_form D free n b ρ τ F G hρ hτ u
      (hb u) (hF u) (hG u) t s
  unfold groundInf signedInf
  rw [hEq, sInf_range_translate _ hB]
  ring

end SignedBackground
end JelliumGroundResponse

#print axioms JelliumGroundResponse.actual_ground_inf_trial
#print axioms JelliumGroundResponse.actual_signed_shift_infimum
