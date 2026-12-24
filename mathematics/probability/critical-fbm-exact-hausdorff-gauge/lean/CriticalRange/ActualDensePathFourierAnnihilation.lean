import CriticalRange.ActualPathLawOfDenseFiniteGrid
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! Fourier determination on actual compact continuous path space,
including signed integrable weights. We use exact finite character
uniqueness on every restriction and the dense-grid measurable embedding.
This is the measure-theoretic step for the L² cylinder density proof,
not a claim of process mixing. -/

open Set Filter MeasureTheory
open scoped ENNReal ComplexConjugate ProbabilityTheory

namespace CriticalRange
noncomputable section

variable {T X : Type*} [MetricSpace T]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace C(T,X)] [BorelSpace C(T,X)]

/-- A unit complex character of an actual finite restriction of the path. -/
def densePathFourierCharacter (D : Set T) (I : Finset D)
    (L : (I → X) →L[ℝ] ℝ) (f : C(T,X)) : ℂ :=
  Complex.exp ((L (finiteDensePathEval D I f) : ℂ)*Complex.I)

theorem densePathFourierCharacter_norm (D : Set T) (I : Finset D)
    (L : (I → X) →L[ℝ] ℝ) (f : C(T,X)) :
    ‖densePathFourierCharacter D I L f‖ = 1 := by
  simp only [densePathFourierCharacter,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,Real.exp_zero]

variable [CompactSpace T] [SecondCountableTopology T]
variable [CompleteSpace X] [SecondCountableTopology X]

theorem densePathFourierCharacter_measurable (D : Set T) (I : Finset D)
    (L : (I → X) →L[ℝ] ℝ) : Measurable (densePathFourierCharacter D I L) := by
  have h : Continuous (fun z : I → X => Complex.exp ((L z : ℂ)*Complex.I)) := by fun_prop
  exact h.measurable.comp (finite_dense_path_eval_measurable (X:=X) D I)

/-- The actual dense restrictions determine any two finite path
measures, not just probabilities. This matters for the two weighted
finite measures produced from an integrable signed path function. -/
theorem finite_continuous_path_measures_eq_of_finite_dense_restrictions
    (D : Set T) (hDc : D.Countable) (hDd : Dense D)
    (μ ν : Measure C(T,X)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : ∀ I : Finset D, μ.map (finiteDensePathEval D I) =
      ν.map (finiteDensePathEval D I)) :
    μ = ν := by
  letI : Countable D := hDc.to_subtype
  let e : C(T,X) → (D → X) := densePathEvaluations D
  have he : MeasurableEmbedding e := dense_path_evaluations_measurableEmbedding D hDc hDd
  have hR (I : Finset D) : Measurable (I.restrict : (D → X) → (I → X)) :=
    measurable_pi_lambda _ fun t => measurable_pi_apply (t:D)
  let G (I : Finset D) : Measure (I → X) := (μ.map e).map I.restrict
  letI (I : Finset D) : IsFiniteMeasure (G I) := by
    change IsFiniteMeasure ((μ.map e).map I.restrict)
    infer_instance
  have hProjμ : IsProjectiveLimit (μ.map e) G := fun _ => rfl
  have hProjν : IsProjectiveLimit (ν.map e) G := by
    intro I
    change (ν.map e).map (I.restrict : (D → X) → (I → X)) =
      (μ.map e).map (I.restrict : (D → X) → (I → X))
    simp only [Measure.map_map (hR I) he.measurable]
    exact (hfin I).symm
  have hG : μ.map e = ν.map e := hProjμ.unique hProjν
  apply Measure.ext
  intro S hS
  have hES : MeasurableSet (e '' S) := he.measurableSet_image.2 hS
  have h := congrArg (fun m : Measure (D → X) => m (e '' S)) hG
  simpa only [Measure.map_apply he.measurable hES,preimage_image_eq S he.injective] using h

/-- Equality of the actual finite complex Fourier tests implies equality
of the two finite continuous-path measures. -/
theorem finite_continuous_path_measures_eq_of_dense_fourier
    (D : Set T) (hDc : D.Countable) (hDd : Dense D)
    (μ ν : Measure C(T,X)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hchar : ∀ (I : Finset D) (L : (I → X) →L[ℝ] ℝ),
      (∫ f, densePathFourierCharacter D I L f ∂μ) =
        ∫ f, densePathFourierCharacter D I L f ∂ν) :
    μ = ν := by
  apply finite_continuous_path_measures_eq_of_finite_dense_restrictions D hDc hDd μ ν
  intro I
  apply Measure.ext_of_charFunDual
  funext L
  have hE := finite_dense_path_eval_measurable (X:=X) D I
  have hC : Continuous (fun z : I → X => Complex.exp ((L z : ℂ)*Complex.I)) := by fun_prop
  simp only [charFunDual_apply]
  rw [integral_map hE.aemeasurable hC.measurable.aestronglyMeasurable,
      integral_map hE.aemeasurable hC.measurable.aestronglyMeasurable]
  exact hchar I L

/-- No nonzero integrable signed path weight annihilates every finite
Fourier cylinder. The positive and negative weighted finite measures
must agree by genuine finite restrictions, then equality of their
Radon densities yields zero a.e. No density or mixing premise. -/
theorem dense_fourier_annihilator_ae_zero
    (D : Set T) (hDc : D.Countable) (hDd : Dense D)
    (μ : Measure C(T,X)) [IsFiniteMeasure μ] (u : C(T,X) → ℝ)
    (hu : Integrable u μ)
    (hzero : ∀ (I : Finset D) (L : (I → X) →L[ℝ] ℝ),
      (∫ f, densePathFourierCharacter D I L f * (u f : ℂ) ∂μ) = 0) :
    u =ᵐ[μ] 0 := by
  let p : C(T,X) → ℝ := fun f => max (u f) 0
  let n : C(T,X) → ℝ := fun f => max (-u f) 0
  have hp : Integrable p μ := hu.pos_part
  have hn : Integrable n μ := hu.neg_part
  have hp0 (f : C(T,X)) : 0 ≤ p f := le_max_right _ _
  have hn0 (f : C(T,X)) : 0 ≤ n f := le_max_right _ _
  have hpn (f : C(T,X)) : p f-n f = u f := by
    dsimp only [p,n]
    rcases le_total (u f) 0 with h | h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  let μp := μ.withDensity (fun f => ENNReal.ofReal (p f))
  let μn := μ.withDensity (fun f => ENNReal.ofReal (n f))
  letI : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hp.2
  letI : IsFiniteMeasure μn := isFiniteMeasure_withDensity_ofReal hn.2
  have hpm : AEMeasurable (fun f => ENNReal.ofReal (p f)) μ := hp.aemeasurable.ennreal_ofReal
  have hnm : AEMeasurable (fun f => ENNReal.ofReal (n f)) μ := hn.aemeasurable.ennreal_ofReal
  have hEq : μp = μn := by
    apply finite_continuous_path_measures_eq_of_dense_fourier D hDc hDd μp μn
    intro I L
    let φ := densePathFourierCharacter D I L
    have hφ : Measurable φ := densePathFourierCharacter_measurable D I L
    have hφb : ∃ C₀ : ℝ, ∀ f : C(T,X), ‖φ f‖ ≤ C₀ :=
      ⟨1,fun f => (densePathFourierCharacter_norm D I L f).le⟩
    have hpb : Integrable (fun f => φ f*(p f : ℂ)) μ :=
      hp.ofReal.bdd_mul hφ.aestronglyMeasurable hφb
    have hnb : Integrable (fun f => φ f*(n f : ℂ)) μ :=
      hn.ofReal.bdd_mul hφ.aestronglyMeasurable hφb
    have hSub :
        (∫ f, φ f*(p f : ℂ) ∂μ) - ∫ f, φ f*(n f : ℂ) ∂μ = 0 := by
      rw [← integral_sub hpb hnb]
      calc
        _ = ∫ f, φ f*(u f : ℂ) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun f => ?_)
          change φ f*(p f : ℂ)-φ f*(n f : ℂ) = φ f*(u f : ℂ)
          rw [← mul_sub,← Complex.ofReal_sub,hpn]
        _ = 0 := hzero I L
    have hP : (∫ f, φ f ∂μp) = ∫ f, φ f*(p f : ℂ) ∂μ := by
      change (∫ f, φ f ∂μ.withDensity (fun f => ENNReal.ofReal (p f))) = _
      rw [integral_withDensity_eq_integral_toReal_smul₀ hpm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) φ]
      exact integral_congr_ae (Eventually.of_forall fun f => by
        change (ENNReal.ofReal (p f)).toReal • φ f = φ f*(p f : ℂ)
        rw [ENNReal.toReal_ofReal (hp0 f),Complex.real_smul,mul_comm])
    have hN : (∫ f, φ f ∂μn) = ∫ f, φ f*(n f : ℂ) ∂μ := by
      change (∫ f, φ f ∂μ.withDensity (fun f => ENNReal.ofReal (n f))) = _
      rw [integral_withDensity_eq_integral_toReal_smul₀ hnm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) φ]
      exact integral_congr_ae (Eventually.of_forall fun f => by
        change (ENNReal.ofReal (n f)).toReal • φ f = φ f*(n f : ℂ)
        rw [ENNReal.toReal_ofReal (hn0 f),Complex.real_smul,mul_comm])
    change (∫ f, φ f ∂μp) = (∫ f, φ f ∂μn)
    rw [hP,hN]
    exact sub_eq_zero.mp hSub
  have hden : (fun f => ENNReal.ofReal (p f)) =ᵐ[μ] (fun f => ENNReal.ofReal (n f)) :=
    (withDensity_eq_iff_of_sigmaFinite hpm hnm).1 hEq
  filter_upwards [hden] with f hf
  have hReal : p f = n f := by
    have ht := congrArg ENNReal.toReal hf
    simpa only [ENNReal.toReal_ofReal (hp0 f),ENNReal.toReal_ofReal (hn0 f)] using ht
  change u f = 0
  rw [← hpn f,hReal,sub_self]

end
end CriticalRange
