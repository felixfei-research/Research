import AABPoissonUnboundedOffers
import Mathlib.Probability.Independence.Integration
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 750000

def poissonTapeProduct {X : Type*} (f : X→ℝ) (s : PoissonRectangleSample X) : ℝ :=
  ∏ i : Fin s.1, f (s.2 i)

theorem poissonTapeProduct_measurable {X : Type*} [MeasurableSpace X]
    (f : X→ℝ) (hf : Measurable f) : Measurable (poissonTapeProduct f) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro k
  change MeasurableSet ((fun x : Fin k→X => ∏ i : Fin k, f (x i)) ⁻¹' s)
  exact (Finset.measurable_prod _ (fun i _ => hf.comp (measurable_pi_apply i))) hs

theorem poisson_pmf_pgf (r : ℝ≥0) (z : ℝ) :
    HasSum (fun k : ℕ => poissonPMFReal r k * z^k) (Real.exp ((r:ℝ)*(z-1))) := by
  have H := (NormedSpace.expSeries_div_hasSum_exp ℝ ((r:ℝ)*z)).mul_left (Real.exp (-(r:ℝ)))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add] at H
  convert H using 1
  · funext k
    unfold poissonPMFReal
    rw [mul_pow]
    ring
  · congr 1
    ring

theorem poisson_marked_product_law {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X→ℝ) (hf : Measurable f) (hf0 : ∀ x,0≤f x) (hf1 : ∀ x,f x≤1) :
    (∫ s,poissonTapeProduct f s ∂poissonRectangleLaw r ν) =
      Real.exp ((r:ℝ)*((∫ x,f x ∂ν)-1)) := by
  haveI := poissonRectangleLaw_probability r ν
  have hi : Integrable (poissonTapeProduct f) (poissonRectangleLaw r ν) := by
    refine Integrable.of_bound (poissonTapeProduct_measurable f hf).aestronglyMeasurable 1 (ae_of_all _ ?_)
    intro s
    unfold poissonTapeProduct
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg (fun i _ => hf0 _))]
    exact Finset.prod_le_one (fun _ _ => hf0 _) (fun _ _ => hf1 _)
  rw [poissonRectangleLaw_expectation r ν _ (poissonTapeProduct_measurable f hf) hi]
  have hk (k : ℕ) : (∫ x, ∏ i : Fin k, f (x i) ∂Measure.pi (fun _ : Fin k => ν)) = (∫ y,f y ∂ν)^k := by
    let μ := Measure.pi (fun _ : Fin k => ν)
    have hm (i : Fin k) : Measurable (fun x : Fin k→X => f (x i)) := hf.comp (measurable_pi_apply i)
    have hInd : iIndepFun (fun i (x : Fin k→X) => f (x i)) μ := iIndepFun_pi (fun _ => hf.aemeasurable)
    rw [hInd.integral_fun_prod_eq_prod_integral (fun i => (hm i).aestronglyMeasurable)]
    have he (i : Fin k) : (∫ x,f (x i) ∂μ) = ∫ y,f y ∂ν := by
      let ev (x : Fin k→X) := x i
      have hmp : MeasurePreserving ev μ ν := measurePreserving_eval (fun _ : Fin k => ν) i
      rw [← hmp.map_eq,integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
    simp_rw [he]
    simp
  unfold poissonRectangleExpected poissonTapeProduct
  simp_rw [hk]
  exact (poisson_pmf_pgf r _).tsum_eq

#print axioms poisson_marked_product_law
end AABFluid
