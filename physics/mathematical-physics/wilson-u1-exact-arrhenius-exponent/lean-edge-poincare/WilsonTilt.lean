import WilsonTensorization

noncomputable section
namespace WilsonUpper
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
variable {X : Type*} [MeasurableSpace X]

def tiltZ (μ : Measure X) (w : X → NNReal) : ℝ := ∫ x, (w x : ℝ) ∂μ

def tiltedLaw (μ : Measure X) (w : X → NNReal) : Measure X :=
  (ENNReal.ofReal (tiltZ μ w))⁻¹ • μ.withDensity (fun x => (w x : ℝ≥0∞))

theorem tiltZ_pos (μ : Measure X) [IsProbabilityMeasure μ] {w : X → NNReal}
    (hw : BoundedMeasurable (fun x => (w x : ℝ))) (a : ℝ) (ha : 0 < a)
    (h₀ : ∀ x, a ≤ w x) : 0 < tiltZ μ w := by
  have h := integral_mono (integrable_const (μ := μ) a) (hw.integrable μ) h₀
  simp [tiltZ] at h ⊢
  exact ha.trans_le h

theorem tiltedLaw_isProbability (μ : Measure X) [IsProbabilityMeasure μ] (w : X → NNReal)
    (hw : BoundedMeasurable (fun x => (w x : ℝ))) (a : ℝ) (ha : 0 < a)
    (h₀ : ∀ x, a ≤ w x) : IsProbabilityMeasure (tiltedLaw μ w) := by
  refine ⟨?_⟩
  have hEq := ofReal_integral_eq_lintegral_ofReal (hw.integrable μ)
    (Filter.Eventually.of_forall fun x => NNReal.coe_nonneg (w x))
  change ENNReal.ofReal (tiltZ μ w) = _ at hEq
  rw [tiltedLaw,Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (ENNReal.ofReal (tiltZ μ w))⁻¹ * (∫⁻ x, (w x : ℝ≥0∞) ∂μ) = 1
  simp_rw [← ENNReal.ofReal_coe_nnreal,← hEq]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (tiltZ_pos μ hw a ha h₀)).ne' ENNReal.ofReal_ne_top

theorem tiltedLaw_integral (μ : Measure X) [IsProbabilityMeasure μ] (w : X → NNReal)
    (hW : Measurable w) (hZ : 0 < tiltZ μ w) (g : X → ℝ) :
    (∫ x, g x ∂tiltedLaw μ w) = (tiltZ μ w)⁻¹ * ∫ x, (w x : ℝ)*g x ∂μ := by
  unfold tiltedLaw
  rw [integral_smul_measure,integral_withDensity_eq_integral_smul hW,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hZ.le,smul_eq_mul]
  rfl

theorem tilted_poincare (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → NNReal) (hW : Measurable w)
    (a b K : ℝ) (ha : 0 < a) (hK : 0 ≤ K)
    (h₀ : ∀ x, a ≤ w x) (h₁ : ∀ x, (w x : ℝ) ≤ b)
    (f G : X → ℝ) (hf : BoundedMeasurable f) (hG : BoundedMeasurable G)
    (hpos : ∀ x, 0 ≤ G x)
    (H : variance f μ ≤ K * ∫ x, G x ∂μ) :
    variance f (tiltedLaw μ w) ≤ (b/a)*K*(∫ x, G x ∂tiltedLaw μ w) := by
  have hw : BoundedMeasurable (fun x => (w x : ℝ)) := by
    refine ⟨measurable_coe_nnreal_real.comp hW,⟨b,fun x => ?_⟩⟩
    simpa [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg (w x))] using h₁ x
  have Z := tiltZ_pos μ hw a ha h₀
  letI : IsProbabilityMeasure (tiltedLaw μ w) := tiltedLaw_isProbability μ w hw a ha h₀
  let c := ∫ x, f x ∂μ
  let F := fun x => (f x-c)^2
  have hF : BoundedMeasurable F := (hf.sub (BoundedMeasurable.const c)).sq
  have hB : 0 ≤ b := Z.le.trans (by
    have Q := integral_mono (hw.integrable μ) (integrable_const (μ := μ) b) h₁
    simpa [tiltZ] using Q)

  have hUpper : (∫ x, (w x : ℝ)*F x ∂μ) ≤ b * (∫ x, F x ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono ((hw.mul hF).integrable μ)
      (((BoundedMeasurable.const b).mul hF).integrable μ)
    intro x
    exact mul_le_mul_of_nonneg_right (h₁ x) (sq_nonneg _)
  have hLower : a * (∫ x, G x ∂μ) ≤ ∫ x, (w x : ℝ)*G x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono (((BoundedMeasurable.const a).mul hG).integrable μ)
      ((hw.mul hG).integrable μ)
    intro x
    exact mul_le_mul_of_nonneg_right (h₀ x) (hpos x)
  have hVar : (∫ x, F x ∂μ) = variance f μ := (variance_eq_integral hf.measurable.aemeasurable).symm
  rw [hVar] at hUpper
  have hUp := hUpper.trans (mul_le_mul_of_nonneg_left H hB)
  have hCoef := mul_le_mul_of_nonneg_left hLower (show 0 ≤ b/a*K by positivity)
  have hTilt := variance_bound_anchor (tiltedLaw μ w) f hf c
  rw [tiltedLaw_integral μ w hW Z] at hTilt ⊢
  apply hTilt.trans
  have hQ : b/a*K*(a*∫ x, G x ∂μ) = b*(K*∫ x, G x ∂μ) := by field_simp
  rw [hQ] at hCoef
  rw [show b/a*K*((tiltZ μ w)⁻¹*∫ x, (w x : ℝ)*G x ∂μ) =
      (tiltZ μ w)⁻¹*(b/a*K*∫ x, (w x : ℝ)*G x ∂μ) by ring]
  exact mul_le_mul_of_nonneg_left (hUp.trans hCoef) (inv_nonneg.mpr Z.le)

#print axioms tilted_poincare
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open MeasureTheory ProbabilityTheory
open scoped BigOperators

def quotientTemperature (m : ℕ) (β : ℝ) (i : Fin (m+2)) : ℝ :=
  if i.val < m then β else 0

def omittedPlaquette (m : ℕ) (x : Fin (m+2) → ℝ) : ℝ :=
  -∑ i : Fin m, x (Fin.castLE (by omega) i)

def quotientTilt (m : ℕ) (β : ℝ) (x : Fin (m+2) → ℝ) : NNReal :=
  (Real.exp (β*Real.cos (omittedPlaquette m x))).toNNReal

def wilsonQuotientLaw (m : ℕ) (β : ℝ) : Measure (Fin (m+2) → ℝ) :=
  tiltedLaw (angleProduct (quotientTemperature m β)) (quotientTilt m β)

theorem quotientTilt_bounds (m : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    Measurable (quotientTilt m β) ∧
      (∀ x, Real.exp (-β) ≤ (quotientTilt m β x : ℝ)) ∧
      ∀ x, (quotientTilt m β x : ℝ) ≤ Real.exp β := by
  constructor
  · apply continuous_real_toNNReal.measurable.comp
    unfold omittedPlaquette
    fun_prop
  constructor <;> intro x <;>
    rw [quotientTilt,Real.coe_toNNReal _ (Real.exp_pos _).le] <;>
    apply Real.exp_le_exp.mpr
  · nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (omittedPlaquette m x)) hβ]
  · nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one (omittedPlaquette m x)) hβ]

/-- The upper bound in the actual independent quotient coordinates, including
the omitted plaquette factor and both uniform period angles. -/
theorem actual_wilson_quotient_poincare (m : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (f : (Fin (m+2) → ℝ) → ℝ) (D : Fin (m+2) → (Fin (m+2) → ℝ) → ℝ)
    (h : CoordinateTests f D) :
    variance f (wilsonQuotientLaw m β) ≤
      (Real.pi^2/2)*Real.exp (2*β) *
        ∫ x, (∑ i, (D i x)^2) ∂wilsonQuotientLaw m β := by
  obtain ⟨hm,hl,hu⟩ := quotientTilt_bounds m β hβ
  let G := fun x : Fin (m+2) → ℝ => ∑ i, (D i x)^2
  have hG : BoundedMeasurable G :=
    BoundedMeasurable.finset_sum _ _ (fun i _ => (h.bounded_D i).sq)
  have H := angleProduct_poincare (quotientTemperature m β)
    (fun i => by unfold quotientTemperature; split <;> positivity) f D h
  have Q := tilted_poincare (angleProduct (quotientTemperature m β)) (quotientTilt m β)
    hm (Real.exp (-β)) (Real.exp β) (Real.pi^2/2) (Real.exp_pos _) (by positivity)
    hl hu f G h.bounded_f hG (fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _) H
  change variance f (wilsonQuotientLaw m β) ≤
    Real.exp β / Real.exp (-β) * (Real.pi^2/2) *
      ∫ x, G x ∂wilsonQuotientLaw m β at Q
  rw [← Real.exp_sub,show β- -β = 2*β by ring,mul_comm _ (Real.pi^2/2)] at Q
  exact Q
#print axioms actual_wilson_quotient_poincare
end WilsonUpper
end
