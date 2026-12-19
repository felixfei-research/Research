import BoseAnalyticL2

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Matrix Matrix.Norms.Operator Topology
noncomputable section
namespace BoseTransfer
open Classical

def kernelAsLocalL2 {E A : Type} [MeasurableSpace A] (m : Measure A)
    (U : Set E) (f : E → A → ℂ) (hf : ∀ z ∈ U, MemLp (f z) 2 m) :
    E → Lp ℂ 2 m := fun z => if h : z ∈ U then (hf z h).toLp (f z) else 0

/-- Independent Cauchy-dominated holomorphy in the complex L² space.
The input family is pointwise locally uniformly approximated by analytic
functions and dominated on an open patch by one real L² envelope. -/
def ClassicalCauchyDominatedL2 : Prop :=
  ∀ {E A : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace A] (m : Measure A) [SigmaFinite m]
    (U : Set E), IsOpen U →
    ∀ (f : E → A → ℂ) (F : ℕ → E → A → ℂ) (G : A → ℝ),
      MemLp G 2 m →
      (∀ᵐ a ∂m, ∀ z ∈ U, ‖f z a‖ ≤ G a) →
      (∀ᵐ a ∂m, ∀ n, AnalyticOnNhd ℂ (fun z => F n z a) U) →
      (∀ᵐ a ∂m, TendstoUniformlyOn (fun n z => F n z a) (fun z => f z a) atTop U) →
      ∀ hf : (∀ z ∈ U, MemLp (f z) 2 m),
        AnalyticOnNhd ℂ (kernelAsLocalL2 m U f hf) U

def actualAnalyticSectorL2 (A B C : ℝ) (hA : 0 < A) (hC : 0 ≤ C) (w : ℤ) :
    ComplexBondParam → Lp ℂ 2 historyProduct :=
  kernelAsLocalL2 historyProduct (pathEnvelopeDomain A B C) (complexUncutSector w)
    (fun z hz => complexUncutSector_memLp hA hC w z hz)

theorem actual_analytic_sector_L2 (cauchyL2 : ClassicalCauchyDominatedL2)
    (A B C : ℝ) (hA : 0 < A) (hC : 0 ≤ C) (w : ℤ) :
    AnalyticOnNhd ℂ (actualAnalyticSectorL2 A B C hA hC w) (pathEnvelopeDomain A B C) := by
  letI : SigmaFinite bondMeasure := bondMeasure_sigmaFinite
  unfold actualAnalyticSectorL2
  apply cauchyL2 historyProduct (pathEnvelopeDomain A B C) (pathEnvelopeDomain_open A B C)
    (complexUncutSector w) (complexCutoffSector w) (realHistoryKernel 1 A B C)
    (real_kernel_memLp (μ:=B) zero_lt_one hA hC)
  · filter_upwards [actual_complex_uncut_ae_uniform_envelope (B:=B) hA hC] with a ha
    intro z hz
    unfold complexUncutSector
    split
    · exact (ha z hz).2.2
    · simpa using (show 0 ≤ realHistoryKernel 1 A B C a from ENNReal.toReal_nonneg)
  · exact Eventually.of_forall (fun a n z _ => complexCutoffSector_analyticAt w n a z)
  · filter_upwards [actual_complex_uniform_cutoff_at_history (B:=B) hA hC] with a ha
    by_cases hh : complexRawSectorCut w a
    · simpa only [complexCutoffSector,complexUncutSector,if_pos hh] using ha
    · simp only [complexCutoffSector,complexUncutSector,if_neg hh]
      rw [Metric.tendstoUniformlyOn_iff]
      intro e he
      exact Eventually.of_forall (fun _ _ _ => by simpa using he)

theorem actual_analytic_sector_L2_specializes (A B C : ℝ) (hA : 0 < A) (hC : 0 ≤ C)
    (w : ℤ) (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J)
    (hz : physicalComplexParameter β U μ J ∈ pathEnvelopeDomain A B C) :
    (actualAnalyticSectorL2 A B C hA hC w (physicalComplexParameter β U μ J) :
      BondHistory×BondHistory → ℂ) =ᵐ[historyProduct]
      fun a => (boseSectorKernelL2 β U μ J hβ hU hJ w a : ℂ) := by
  unfold actualAnalyticSectorL2 kernelAsLocalL2
  rw [dif_pos hz]
  refine (MemLp.coeFn_toLp _).trans ?_
  refine (complex_sector_physical_specialization_ae β U μ J hβ hU hJ w).trans ?_
  filter_upwards [MemLp.coeFn_toLp (blockReal_memLp β U μ J hβ hU hJ w)] with a ha
  change boseSectorKernelL2 β U μ J hβ hU hJ w a = blockRealKernel β U μ J w a at ha
  rw [ha]

#print axioms actual_analytic_sector_L2
#print axioms actual_analytic_sector_L2_specializes
end BoseTransfer
