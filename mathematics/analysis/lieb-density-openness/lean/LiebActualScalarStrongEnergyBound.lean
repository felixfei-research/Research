import LiebActualBGraphDiagonalStrong

/-! Strong L² convergence implies uniform squared-energy bounds
for the actual physical scalar sequence, including the finite prefix. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem actual_scalar_strong_energy_bound (f : ℕ→X→ℝ) (g : X→ℝ)
    (hf : ∀ n,MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n=>∫ x,(f n x-g x)^2 ∂μ) atTop (𝓝 0)) :
    ∃ C : ℝ,∀ n,(∫ x,(f n x)^2 ∂μ)≤C := by
  have hI n := (memLp_two_iff_integrable_sq (hf n).aestronglyMeasurable).mp (hf n)
  have hgI := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hD n : Integrable (fun x=>(f n x-g x)^2) μ := (memLp_two_iff_integrable_sq ((hf n).sub hg).aestronglyMeasurable).mp ((hf n).sub hg)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1)))
  let C := 2+2*(∫ x,(g x)^2 ∂μ)+∑ n ∈ Finset.range k,∫ x,(f n x)^2 ∂μ
  have hP : 0≤∑ n ∈ Finset.range k,∫ x,(f n x)^2 ∂μ := Finset.sum_nonneg (fun n _=>integral_nonneg (fun _=>sq_nonneg _))
  have hG : 0≤∫ x,(g x)^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
  refine ⟨C,?_⟩
  intro n
  by_cases hn : n<k
  · have hh := Finset.single_le_sum (f:=fun n=>∫ x,(f n x)^2 ∂μ)
      (fun i _=>integral_nonneg (fun _=>sq_nonneg _)) (Finset.mem_range.mpr hn)
    dsimp [C]
    linarith only [hh,hG]
  · have hh : (∫ x,(f n x)^2 ∂μ)≤2*(∫ x,(f n x-g x)^2 ∂μ)+2*(∫ x,(g x)^2 ∂μ) := by
      rw [←integral_const_mul,←integral_const_mul,←integral_add ((hD n).const_mul _) (hgI.const_mul _)]
      apply integral_mono (hI n) (((hD n).const_mul _).add (hgI.const_mul _))
      intro x
      change (f n x)^2≤2*(f n x-g x)^2+2*(g x)^2
      nlinarith only [sq_nonneg (f n x-2*g x)]
    have hnk := hk n (le_of_not_gt hn)
    change (∫ x,(f n x-g x)^2 ∂μ)<1 at hnk
    dsimp [C]
    linarith only [hh,hnk,hP]
#print axioms actual_scalar_strong_energy_bound
end LiebFiniteSpinSewing
