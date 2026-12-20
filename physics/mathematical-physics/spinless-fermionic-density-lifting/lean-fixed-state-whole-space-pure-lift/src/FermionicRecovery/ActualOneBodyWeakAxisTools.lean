import FermionicRecovery.NonnegativeRootZeroLocality
import FermionicReservoir.EuclideanWeakTranslation

/-!
# Exact two-sided weak coordinate tools for the true one-body roots

The already verified positive shift estimate is transported through
literal Lebesgue translation to negative steps. Weak test linearity
is shown by integrability of actual functions times actual compact
tests and derivatives. These tools do not assume a chain rule.
-/
open MeasureTheory Set Filter Function
open scoped ContDiff Topology
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 800000

section General
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

theorem literal_weak_test_affine_combination
    (v : X) (u w a b : X → ℝ)
    (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (r s : ℝ)
    (hU : IsWeakDirectionalDerivative (μ := μ) v u a)
    (hW : IsWeakDirectionalDerivative (μ := μ) v w b) :
    IsWeakDirectionalDerivative (μ := μ) v (fun x => r*u x+s*w x) (fun x => r*a x+s*b x) := by
  intro φ hφ hK
  let V (x : X) := fderiv ℝ φ x v
  have hφL : MemLp φ 2 μ := actualSmoothTest_memLp (μ := μ) ⟨φ,hφ,hK⟩
  have hVC : Continuous V := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hVK : HasCompactSupport V := hK.fderiv_apply ℝ v
  have hVL : MemLp V 2 μ := (memLp_two_iff_integrable_sq hVC.aestronglyMeasurable).mpr
    ((hVC.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using hVK.mul_right))
  have h₁ : Integrable (fun x => r*(V x*u x)) μ := (hVL.integrable_mul hu).const_mul r
  have h₂ : Integrable (fun x => s*(V x*w x)) μ := (hVL.integrable_mul hw).const_mul s
  have h₃ : Integrable (fun x => r*(φ x*a x)) μ := (hφL.integrable_mul ha).const_mul r
  have h₄ : Integrable (fun x => s*(φ x*b x)) μ := (hφL.integrable_mul hb).const_mul s
  have hL (x : X) : V x*(r*u x+s*w x) = r*(V x*u x)+s*(V x*w x) := by ring
  have hR (x : X) : φ x*(r*a x+s*b x) = r*(φ x*a x)+s*(φ x*b x) := by ring
  change (∫ x, V x*(r*u x+s*w x) ∂μ) = -(∫ x, φ x*(r*a x+s*b x) ∂μ)
  simp_rw [hL,hR]
  rw [integral_add h₁ h₂,integral_add h₃ h₄]
  simp_rw [integral_const_mul]
  unfold V
  rw [hU φ hφ hK,hW φ hφ hK]
  ring

end General

variable {d : ℕ}

theorem actual_weak_body_coordinate_all_step_sq_bound
    (i : Fin (d+1)) (a q : PhysicalPoint d → ℝ) (ha : Measurable a) (hq : Measurable q)
    (ha₂ : Integrable (fun x => a x^2) volume) (hq₂ : Integrable (fun x => q x^2) volume)
    (hW : IsWeakEuclidCoordDerivative i a q) (h : ℝ) :
    (∫ x, (a (x+h • EuclideanSpace.single i (1:ℝ))-a x)^2) ≤ h^2*∫ x, q x^2 := by
  let v : PhysicalPoint d := EuclideanSpace.single i (1:ℝ)
  have hBasis (r : ℝ) : r • v = EuclideanSpace.single i r := by
    apply PiLp.ext
    intro j
    by_cases hij : j=i <;> simp [v,PiLp.smul_apply,EuclideanSpace.single_apply,hij]
  have hPos (r : ℝ) (hr : 0 < r) :
      (∫ x, (a (x+r • v)-a x)^2) ≤ r^2*∫ x, q x^2 := by
    rw [hBasis]
    exact weakEuclidCoordinate_positive_shift_sq_le i a q ha hq ha₂ hq₂ hW hr
  rcases lt_trichotomy h 0 with hNeg | hZero | hPos'
  · let T := MeasurableEquiv.addRight (h • v)
    have hT : MeasurePreserving T (volume : Measure (PhysicalPoint d)) volume :=
      measurePreserving_add_right _ _
    have hI := hT.integral_comp' (fun x : PhysicalPoint d => (a (x+(-h) • v)-a x)^2)
    have hEq (x : PhysicalPoint d) :
        (a (T x+(-h) • v)-a (T x))^2 = (a (x+h • v)-a x)^2 := by
      change (a ((x+h • v)+(-h) • v)-a (x+h • v))^2 = _
      rw [neg_smul,add_neg_cancel_right]
      ring
    simp_rw [hEq] at hI
    exact hI.le.trans (by simpa only [neg_sq] using hPos (-h) (neg_pos.mpr hNeg))
  · simp [hZero]
  · exact hPos h hPos'

theorem actual_weak_body_coordinate_strong_quotients
    (i : Fin (d+1)) (a q : PhysicalPoint d → ℝ) (ha : Measurable a) (hq : Measurable q)
    (ha₂ : Integrable (fun x => a x^2) volume) (hq₂ : Integrable (fun x => q x^2) volume)
    (hW : IsWeakEuclidCoordDerivative i a q) :
    let v : PhysicalPoint d := EuclideanSpace.single i (1:ℝ)
    Tendsto (fun k => ∫ x, (literalForwardQuotient v a k x-q x)^2) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ x, (literalForwardQuotient (-v) a k x+q x)^2) atTop (𝓝 0) := by
  let v : PhysicalPoint d := EuclideanSpace.single i (1:ℝ)
  have hT (w : PhysicalPoint d) : MeasurePreserving (fun x : PhysicalPoint d => x+w) volume volume :=
    measurePreserving_add_right _ _
  have hF : IsWeakDirectionalDerivative (μ := volume) v a q := hW
  have hSh := actual_weak_body_coordinate_all_step_sq_bound i a q ha hq ha₂ hq₂ hW
  refine ⟨literal_strong_real_directional_quotient v a q ha hq ha₂ hq₂ hT
    (literal_compact_tests_dense_particle d) hF (fun h _ => hSh h),?_⟩
  have hR := literal_strong_real_directional_quotient (-v) a (fun x => -q x) ha hq.neg ha₂
    (by simpa only [neg_sq] using hq₂) hT (literal_compact_tests_dense_particle d)
    (literal_weak_neg_axis hF)
    (fun h _ => by simpa only [smul_neg,neg_smul,neg_sq] using hSh (-h))
  simpa only [sub_neg_eq_add] using hR

end FermionicRecovery
