import GinibreBulkUniformKernel
import GinibreBulkOfficialKernel

open MeasureTheory Filter Set Matrix
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real Matrix
namespace GinibreWall
noncomputable section

/-- Actual finite Gram kernel of the conditioned Ginibre law in microscopic coordinates. -/
def bulkActualPhysicalKernel (n : ℕ) (y₀ a : ℝ) (p : BulkPair) : ℂ :=
    ∑ i, bulkOfficialPhi n y₀ a p.1.1 p.1.2 i *
      (((wallGramExp (n+1) (bulkN n) a)⁻¹).mulVec
        (fun j => star (bulkOfficialPhi n y₀ a p.2.1 p.2.2 j))) i

/-- Remove the harmless phase in the physical kernel. -/
def bulkGaugeCorrection (y₀ : ℝ) (p : BulkPair) : ℂ :=
    Complex.exp ((y₀*(p.1.1-p.2.1):ℝ)*Complex.I)

def bulkActualPhaseFreeLimit (y₀ a : ℝ) (p : BulkPair) : ℂ :=
    (((2*Real.pi:ℝ)⁻¹:ℝ):ℂ) *
      ∫ k in Ioo (-(Real.sqrt (2-y₀^2))) (Real.sqrt (2-y₀^2)),
        bulkKernelIntegrand a p.1.1 p.1.2 p.2.1 p.2.2 k

theorem bulk_actual_original_physical_kernel_uniformOn_compact (y₀ a : ℝ)
    (ha : Real.sqrt 2 ≤ a) (hy : y₀^2 < 2) (K : Set BulkPair) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => bulkActualPhysicalKernel n y₀ a)
      (fun p => bulkPrintedKernel y₀ a p.1.1 p.1.2 p.2.1 p.2.2) atTop K := by
  simpa only [bulk_actual_official_kernel,bulkActualPhysicalKernel] using
    bulk_actual_kernel_uniformOn_compact y₀ a ha hy K hK

theorem bulk_actual_original_phase_free_kernel_uniformOn_compact (y₀ a : ℝ)
    (ha : Real.sqrt 2 ≤ a) (hy : y₀^2 < 2) (K : Set BulkPair) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n p => bulkGaugeCorrection y₀ p * bulkActualPhysicalKernel n y₀ a p)
      (bulkActualPhaseFreeLimit y₀ a) atTop K := by
  have hc : Continuous (bulkGaugeCorrection y₀) := by unfold bulkGaugeCorrection; fun_prop
  have hh : TendstoLocallyUniformly (fun n p => bulkGaugeCorrection y₀ p * bulkActualPhysicalKernel n y₀ a p)
      (fun p => bulkGaugeCorrection y₀ p * bulkPrintedKernel y₀ a p.1.1 p.1.2 p.2.1 p.2.2) atTop := by
    apply bulk_locallyUniform_of_joint
    intro x
    have h : Tendsto (fun p : ℕ × BulkPair => bulkKernelFinite p.1 y₀ a
        p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) (atTop ×ˢ 𝓝 x)
        (𝓝 (bulkPrintedKernel y₀ a x.1.1 x.1.2 x.2.1 x.2.2)) :=
      bulkKernel_joint_tendsto ha hy tendsto_fst
      ((continuous_fst.comp continuous_fst).continuousAt.tendsto.comp tendsto_snd)
      ((continuous_snd.comp continuous_fst).continuousAt.tendsto.comp tendsto_snd)
      ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp tendsto_snd)
      ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp tendsto_snd)
    simpa only [bulk_actual_official_kernel,bulkActualPhysicalKernel] using
      ((hc.tendsto x).comp tendsto_snd).mul h
  have H (p : BulkPair) : bulkGaugeCorrection y₀ p * bulkPrintedKernel y₀ a p.1.1 p.1.2 p.2.1 p.2.2 =
      bulkActualPhaseFreeLimit y₀ a p := by
    unfold bulkGaugeCorrection bulkPrintedKernel bulkActualPhaseFreeLimit
    rw [← mul_assoc,← mul_assoc,← Complex.exp_add]
    push_cast
    rw [neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
  have hv := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp hh.tendstoLocallyUniformlyOn
  simpa only [H] using hv

#print axioms bulk_actual_original_physical_kernel_uniformOn_compact
#print axioms bulk_actual_original_phase_free_kernel_uniformOn_compact
end
end GinibreWall
