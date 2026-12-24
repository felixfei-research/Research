import LiebActualRegularizedResidualB

/-! Strong L² continuity of actual signed bounded scalar coefficients
depending continuously on two strongly convergent scalar inputs.
The proof extracts a common almost-everywhere subsequence and uses
the established weighted-slice strong multiplication lemma. -/
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem actual_signed_pair_multiplier_strong (A : ℝ×ℝ→ℝ) (hA : Continuous A)
    (C : ℝ) (hC : 0≤C) (hBound : ∀ p,|A p|≤C)
    (r s D : ℕ→X→ℝ) (r0 s0 D0 : X→ℝ)
    (hr : ∀ n,MemLp (r n) 2 μ) (hs : ∀ n,MemLp (s n) 2 μ) (hD : ∀ n,MemLp (D n) 2 μ)
    (hr0 : MemLp r0 2 μ) (hs0 : MemLp s0 2 μ) (hD0 : MemLp D0 2 μ)
    (hR : Tendsto (fun n=>∫ x,(r n x-r0 x)^2 ∂μ) atTop (𝓝 0))
    (hS : Tendsto (fun n=>∫ x,(s n x-s0 x)^2 ∂μ) atTop (𝓝 0))
    (hG : Tendsto (fun n=>∫ x,(D n x-D0 x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(A (r n x,s n x)*D n x-A (r0 x,s0 x)*D0 x)^2 ∂μ) atTop (𝓝 0) := by
  have hR' : Tendsto (fun n=>∫ x,‖r n x-r0 x‖^2 ∂μ) atTop (𝓝 0) := by simpa only [Real.norm_eq_abs,sq_abs] using hR
  have hS' : Tendsto (fun n=>∫ x,‖s n x-s0 x‖^2 ∂μ) atTop (𝓝 0) := by simpa only [Real.norm_eq_abs,sq_abs] using hS
  have hRI n := (memLp_two_iff_integrable_sq_norm ((hr n).sub hr0).aestronglyMeasurable).mp ((hr n).sub hr0)
  have hSI n := (memLp_two_iff_integrable_sq_norm ((hs n).sub hs0).aestronglyMeasurable).mp ((hs n).sub hs0)
  let L n x := A (r n x,s n x)
  let l x := A (r0 x,s0 x)
  have hLM n : AEStronglyMeasurable (L n) μ := hA.comp_aestronglyMeasurable ((hr n).aestronglyMeasurable.prodMk (hs n).aestronglyMeasurable)
  have hlM : AEStronglyMeasurable l μ := hA.comp_aestronglyMeasurable (hr0.aestronglyMeasurable.prodMk hs0.aestronglyMeasurable)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ks,hks,hRae⟩ := (actual_L2_error_tendstoInMeasure_without_limit_measurability μ (fun n=>r (ns n)) r0 (fun n=>hRI (ns n)) (hR'.comp hns)).exists_seq_tendsto_ae
  obtain ⟨ms,hms,hSae⟩ := (actual_L2_error_tendstoInMeasure_without_limit_measurability μ (fun n=>s (ns (ks n))) s0 (fun n=>hSI (ns (ks n))) ((hS'.comp hns).comp hks.tendsto_atTop)).exists_seq_tendsto_ae
  let idx n := ns (ks (ms n))
  have hIdx : Tendsto idx atTop atTop := (hns.comp hks.tendsto_atTop).comp hms.tendsto_atTop
  have hAe : ∀ᵐ x ∂μ,D0 x=0 ∨ Tendsto (fun n=>L (idx n) x) atTop (𝓝 (l x)) := by
    filter_upwards [hRae,hSae] with x hx hy
    right
    exact (hA.tendsto _).comp ((hx.comp hms.tendsto_atTop).prodMk_nhds hy)
  have h := actual_weighted_slice_strong_multiplication μ D0 (fun n=>D (idx n)) l (fun n=>L (idx n)) C hC
    (fun x=>by simpa only [Real.norm_eq_abs] using hBound (r0 x,s0 x))
    (fun n x=>by simpa only [Real.norm_eq_abs] using hBound (r (idx n) x,s (idx n) x))
    hD0.aestronglyMeasurable (fun n=>(hD (idx n)).aestronglyMeasurable)
    hlM (fun n=>hLM (idx n)) ((memLp_two_iff_integrable_sq hD0.aestronglyMeasurable).mp hD0)
    (fun n=>(memLp_two_iff_integrable_sq (hD (idx n)).aestronglyMeasurable).mp (hD (idx n)))
    (fun n=>(memLp_two_iff_integrable_sq ((hD (idx n)).sub hD0).aestronglyMeasurable).mp ((hD (idx n)).sub hD0))
    (hG.comp hIdx) hAe
  refine ⟨fun n=>ks (ms n),?_⟩
  simpa only [Real.norm_eq_abs,sq_abs,smul_eq_mul,mul_comm,idx,L,l,Function.comp_apply] using h
#print axioms actual_signed_pair_multiplier_strong
end LiebFiniteSpinSewing
