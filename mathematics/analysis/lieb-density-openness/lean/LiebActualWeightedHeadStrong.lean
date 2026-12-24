import LiebActualWeightedFibreRepresentation

/-! Actual weighted product strong continuity in the physical head
slot from the literal density law: normalize the true L² tail
fibres, extract a common strong/pointwise subsequence, use locality
on density nodes, and transfer the integrated weighted limit back
to actual configuration space. -/
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)
local notation "J" => Fin (N+1)
local notation "V" => ActualSpinFibre N s K
local notation "L" => Lp V 2 (volume : Measure Y)

theorem actual_weighted_physical_head_strong (F : ℕ→ActualPhysicalConfigApprox N d V) (F0 : ActualPhysicalConfigApprox N d V)
    (r D : ℕ→E→ℝ) (r0 D0 : E→ℝ)
    (hr : ∀ n,Measurable (r n)) (hD : ∀ n,Measurable (D n)) (hr0 : Measurable r0) (hD0 : Measurable D0)
    (hDM : ∀ n,MemLp (D n) 2) (hDM0 : MemLp D0 2)
    (hrn : ∀ n x,0≤r n x) (hrn0 : ∀ x,0≤r0 x)
    (hR : ∀ n,∀ᵐ x ∂volume,(r n x)^2=actualSpinPhysicalDensity (F n).value x)
    (hR0 : ∀ᵐ x ∂volume,(r0 x)^2=actualSpinPhysicalDensity F0.value x)
    (hz : ∀ n,∀ᵐ x ∂volume,r n x=0→D n x=0)
    (hz0 : ∀ᵐ x ∂volume,r0 x=0→D0 x=0)
    (hF : Tendsto (fun n=>∫ x,‖(F n).value x-F0.value x‖^2) atTop (𝓝 0))
    (hDs : Tendsto (fun n=>∫ x,(D n x-D0 x)^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖actualDensityWeightedSlot (r n) (D n) (F n).value 0 x-
      actualDensityWeightedSlot r0 D0 F0.value 0 x‖^2) atTop (𝓝 0) := by
  let Q n := actualPhysicalHeadFibre (F n).value
  let Q0 := actualPhysicalHeadFibre F0.value
  let C := (Real.sqrt ((N+1:ℕ):ℝ))⁻¹
  let B n := actualBoundedPhysicalHeadFibre (F n).value
  let B0 := actualBoundedPhysicalHeadFibre F0.value
  let U n := actualDensityWeightedSlot (r n) (D n) (F n).value 0
  let U0 := actualDensityWeightedSlot r0 D0 F0.value 0
  have hQM n : MemLp (Q n) 2 := actual_physical_head_fibre_MemLp (F n)
  have hQ0M : MemLp Q0 2 := actual_physical_head_fibre_MemLp F0
  have hQs : Tendsto (fun n=>∫ x,‖Q n x-Q0 x‖^2) atTop (𝓝 0) := by
    apply hF.congr'
    filter_upwards [] with n
    exact (actual_physical_head_fibre_difference_energy (F n).value F0.value (F n).valueMem F0.valueMem).symm
  have hQI n := (memLp_two_iff_integrable_sq_norm ((hQM n).sub hQ0M).aestronglyMeasurable).mp ((hQM n).sub hQ0M)
  have hUM n : MemLp (U n) 2 := (actual_density_weighted_head_L2 (r n) (D n) (F n).value
    (hr n) (hD n) (hDM n) (F n).valueMem (hR n) (hz n)).1
  have hU0M : MemLp U0 2 := (actual_density_weighted_head_L2 r0 D0 F0.value hr0 hD0 hDM0 F0.valueMem hR0 hz0).1
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,hms,hAe⟩ := (actual_L2_error_tendstoInMeasure_without_limit_measurability volume (fun n=>Q (ns n)) Q0
    (fun n=>hQI (ns n)) (hQs.comp hns)).exists_seq_tendsto_ae
  let idx n := ns (ms n)
  have hidx : Tendsto idx atTop atTop := hns.comp hms.tendsto_atTop
  have hQ0norm := actual_physical_head_fibre_density F0.value F0.valueMem r0 hR0
  have hPt : ∀ᵐ x ∂volume,D0 x=0 ∨ Tendsto (fun n=>B (idx n) x) atTop (𝓝 (B0 x)) := by
    filter_upwards [hAe,hQ0norm,hz0] with x hx hq hz
    by_cases hD : D0 x=0
    · exact Or.inl hD
    · have hr : r0 x≠0 := fun h=>hD (hz h)
      have hq0 : Q0 x≠0 := by
        intro h
        change (r0 x)^2=((N+1:ℕ):ℝ)*‖Q0 x‖^2 at hq
        rw [h,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] at hq
        exact hr (by nlinarith)
      right
      have ht := actual_Hilbert_direction_tendsto (fun n=>Q (idx n) x) (Q0 x) hq0 hx
      exact ht.const_smul C
  have h := actual_weighted_slice_strong_multiplication volume D0 (fun n=>D (idx n)) B0 (fun n=>B (idx n))
    C (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (actual_bounded_physical_head_fibre_bound F0.value) (fun n=>actual_bounded_physical_head_fibre_bound (F (idx n)).value)
    hDM0.aestronglyMeasurable (fun n=>(hDM (idx n)).aestronglyMeasurable)
    (actual_bounded_physical_fibre_measurable F0) (fun n=>actual_bounded_physical_fibre_measurable (F (idx n)))
    ((memLp_two_iff_integrable_sq hDM0.aestronglyMeasurable).mp hDM0)
    (fun n=>(memLp_two_iff_integrable_sq (hDM (idx n)).aestronglyMeasurable).mp (hDM (idx n)))
    (fun n=>(memLp_two_iff_integrable_sq ((hDM (idx n)).sub hDM0).aestronglyMeasurable).mp ((hDM (idx n)).sub hDM0))
    (hDs.comp hidx) hPt
  refine ⟨ms,?_⟩
  change Tendsto (fun n=>∫ x,‖U (idx n) x-U0 x‖^2) atTop (𝓝 0)
  apply h.congr'
  filter_upwards [] with n
  rw [←actual_physical_head_fibre_difference_energy (U (idx n)) U0 (hUM (idx n)) hU0M]
  apply integral_congr_ae
  filter_upwards [actual_weighted_physical_head_fibre_representation (r (idx n)) (D (idx n)) (F (idx n)).value
    (F (idx n)).valueMem (hUM (idx n)) (hrn (idx n)) (hR (idx n)),
    actual_weighted_physical_head_fibre_representation r0 D0 F0.value F0.valueMem hU0M hrn0 hR0] with x hx hy
  change ‖D (idx n) x • B (idx n) x-D0 x • B0 x‖^2=‖actualPhysicalHeadFibre (U (idx n)) x-actualPhysicalHeadFibre U0 x‖^2
  rw [hx,hy]
#print axioms actual_weighted_physical_head_strong
end LiebFiniteSpinSewing
