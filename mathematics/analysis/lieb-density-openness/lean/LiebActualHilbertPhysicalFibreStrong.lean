import LiebActualHilbertPhysicalFibreL2

/-! Strong product convergence induces actual fibre L² strong convergence.
Measurability of the limiting fibre is derived from the measurable
approximants and their nonnegative integrated square errors. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing

theorem actual_Hilbert_fibre_L2_strong_approximation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f : ℕ→X×Y→V) (g : X×Y→V)
    (hf : ∀ n,MemLp (f n) 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν))
    (hM : ∀ n,AEStronglyMeasurable (actualHilbertFibreL2 ν (f n)) μ)
    (hL : Tendsto (fun n=>∫ z,‖f n z-g z‖^2 ∂μ.prod ν) atTop (𝓝 0)) :
    MemLp (actualHilbertFibreL2 ν g) 2 μ ∧ (∀ n,MemLp (actualHilbertFibreL2 ν (f n)) 2 μ) ∧
    Tendsto (fun n=>∫ x,‖actualHilbertFibreL2 ν (f n) x-actualHilbertFibreL2 ν g x‖^2 ∂μ) atTop (𝓝 0) := by
  have hI (n) := (actual_Hilbert_fibre_L2_difference_square_integrable μ ν (f n) g (hf n) hg).1
  have hS : Tendsto (fun n=>∫ x,‖actualHilbertFibreL2 ν (f n) x-actualHilbertFibreL2 ν g x‖^2 ∂μ) atTop (𝓝 0) := by
    simp_rw [(actual_Hilbert_fibre_L2_difference_square_integrable μ ν (f _) g (hf _) hg).2]
    exact hL
  obtain ⟨ns,_,hAe⟩ := (actual_L2_error_tendstoInMeasure_without_limit_measurability μ _ _ hI hS).exists_seq_tendsto_ae
  have hgM := aestronglyMeasurable_of_tendsto_ae atTop (fun n=>hM (ns n)) hAe
  refine ⟨(memLp_two_iff_integrable_sq_norm hgM).mpr (actual_Hilbert_fibre_L2_norm_square_integrable μ ν g hg).1,
    fun n=>(memLp_two_iff_integrable_sq_norm (hM n)).mpr (actual_Hilbert_fibre_L2_norm_square_integrable μ ν (f n) (hf n)).1,hS⟩

#print axioms actual_Hilbert_fibre_L2_strong_approximation
end LiebFiniteSpinSewing

