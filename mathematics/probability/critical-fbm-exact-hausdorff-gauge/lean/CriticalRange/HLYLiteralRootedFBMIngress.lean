import CriticalRange.ActualFBMAnchorTransport
import CriticalRange.HLYActualRootedFBMEdgeLower
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.Module.LinearMapPiProd

/-! The archived literal finite fBM law supplies the original joint rooted
sample. The given measure product is over spatial coordinates, not over
edges. Site labels are retained, including repeated sites and the anchor. -/

noncomputable section

open Function MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal

namespace CriticalRange

section GaussianPi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private def hlyFinConsCLM (n : ℕ) :
    (E × (Fin n → E)) →L[ℝ] (Fin (n + 1) → E) :=
  ContinuousLinearMap.pi
    (Fin.cons (ContinuousLinearMap.fst ℝ E (Fin n → E)) fun j =>
      (ContinuousLinearMap.proj j : (Fin n → E) →L[ℝ] E).comp
        (ContinuousLinearMap.snd ℝ E (Fin n → E)))

private theorem hly_finConsCLM_eq_measurable_inverse (n : ℕ) :
    (hlyFinConsCLM (E := E) n : E × (Fin n → E) → Fin (n + 1) → E) =
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm :
        E × (Fin n → E) → Fin (n + 1) → E) := by
  funext p j
  refine Fin.cases ?_ (fun k => ?_) j <;>
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero', hlyFinConsCLM,
      ContinuousLinearMap.pi_apply, Fin.cons_zero, Fin.cons_succ] <;> rfl

/-- Finite products of Gaussian row laws, allowing singular rows and zero
rows. The only product step is Mathlib's binary Gaussian product. -/
private theorem hly_isGaussian_pi_fin (n : ℕ) (μ : Fin n → Measure E)
    (hμ : ∀ i, IsGaussian (μ i)) : IsGaussian (Measure.pi μ) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty μ (Fin.elim0 : Fin 0 → E)]
    infer_instance
  | succ n ih =>
    letI : ∀ i, SigmaFinite (μ i) := fun i => by
      letI : IsGaussian (μ i) := hμ i
      infer_instance
    letI : IsGaussian (μ 0) := hμ 0
    letI : IsGaussian (Measure.pi (fun j : Fin n => μ j.succ)) :=
      ih (fun j : Fin n => μ j.succ) (fun j => hμ j.succ)
    have himage :
        ((μ 0).prod (Measure.pi (fun j : Fin n => μ j.succ))).map
          (hlyFinConsCLM (E := E) n) = Measure.pi μ := by
      rw [hly_finConsCLM_eq_measurable_inverse]
      simpa only [Fin.zero_succAbove] using
        (measurePreserving_piFinSuccAbove μ (0 : Fin (n + 1))).symm.map_eq
    rw [← himage]
    exact isGaussian_map (hlyFinConsCLM (E := E) n)

end GaussianPi

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] {N d : ℕ}

private def hlyRootedSampleTranspose (d : ℕ) :
    (Fin d → Option V → ℝ) →L[ℝ] ((Option V × Fin d) → ℝ) :=
  ContinuousLinearMap.pi fun a =>
    (ContinuousLinearMap.proj a.1 : (Option V → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj a.2 : (Fin d → Option V → ℝ) →L[ℝ] (Option V → ℝ))

private theorem hly_literal_finite_eval_measurable
    (x : Ω × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable x) (site : Option V → EuclideanSpace ℝ (Fin N)) :
    Measurable (literalFBMFiniteEval x site) :=
  measurable_pi_lambda _ (fun a => measurable_pi_lambda _ (fun j =>
    (PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin d => ℝ) a).measurable.comp
      (hx.comp (measurable_id.prodMk measurable_const))))

/-- Exact original-law ingress at arbitrary finite rooted sites. The
archived coordinate product is pushed forward through the concrete
transpose, then the archived mean and covariance are pulled back to P.
This theorem does not impose independence on rooted edges. -/
theorem hly_rooted_fbm_finite_input_of_literal_law (P : Measure Ω)
    (x : Ω × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable x) {H : ℝ} (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (site : Option V → EuclideanSpace ℝ (Fin N)) :
    HLYRootedFBMFiniteInput P (fun ω t => x (ω, t)) H site := by
  classical
  let T := hlyRootedSampleTranspose (V := V) d
  have hT : Measurable T := T.continuous.measurable
  have hFull : Measurable (literalFBMFiniteEval x site) :=
    hly_literal_finite_eval_measurable x hx site
  have hPoint : (T ∘ literalFBMFiniteEval x site) =
      hlyRootedPointArray (fun ω t => x (ω, t)) site := rfl
  have hRow (a : Fin d) :
      Measurable (fun ω => literalFBMFiniteEval x site ω a) :=
    (measurable_pi_apply a).comp hFull
  have hPointMeas : Measurable (hlyRootedPointArray (fun ω t => x (ω, t)) site) := by
    rw [← hPoint]
    exact hT.comp hFull
  refine ⟨hPointMeas.aemeasurable, ?_, ?_, ?_⟩
  · have hMap :
        P.map (hlyRootedPointArray (fun ω t => x (ω, t)) site) =
          (Measure.pi (literalFBMScalarFiniteLaw P x site)).map T := by
      rw [← hPoint, ← Measure.map_map hT hFull, law.coordinateProduct site]
    letI : IsGaussian (Measure.pi (literalFBMScalarFiniteLaw P x site)) :=
      hly_isGaussian_pi_fin d (literalFBMScalarFiniteLaw P x site)
        (fun a => law.gaussian site a)
    rw [hMap]
    exact isGaussian_map T
  · intro q
    let f : Ω → Option V → ℝ := fun ω => literalFBMFiniteEval x site ω q.2
    have hf : Measurable f := hRow q.2
    have hc : Continuous (fun y : Option V → ℝ => y q.1) := continuous_apply q.1
    have hm : (∫ y : Option V → ℝ, y q.1 ∂P.map f) = (∫ ω, f ω q.1 ∂P) :=
      integral_map hf.aemeasurable hc.aestronglyMeasurable
    exact hm.symm.trans (law.centered site q.2 q.1)
  · intro i j a
    let f : Ω → Option V → ℝ := fun ω => literalFBMFiniteEval x site ω a
    have hf : Measurable f := hRow a
    have hci : Continuous (fun y : Option V → ℝ => y i) := continuous_apply i
    have hcj : Continuous (fun y : Option V → ℝ => y j) := continuous_apply j
    have hm : covariance (fun y : Option V → ℝ => y i)
          (fun y : Option V → ℝ => y j) (P.map f) =
        covariance (fun ω => f ω i) (fun ω => f ω j) P :=
      covariance_map_fun hci.aestronglyMeasurable hcj.aestronglyMeasurable hf.aemeasurable
    exact hm.symm.trans (law.covariance site a i j)

end CriticalRange
