import LiebActualBGradientBranch

/-! The physical b graph's Cartesian jets vanish at equality under
the original E scaling. Earlier literal pointwise coefficients and
DCT estimates are applied to the actual realized derivative branch. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "X" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

theorem actual_B_graph_gradient_diagonal_ae (r s : ℕ→ActualPhysicalRootApprox d) (r0 : ActualPhysicalRootApprox d)
    (E : ℕ→ℝ) (hE : ∀ n,0<E n) (hEL : Tendsto E atTop (𝓝 0))
    (hr : ∀ n x,0≤(r n).f x) (hs : ∀ n x,0≤(s n).f x) (hr0 : ∀ x,0≤r0.f x)
    (hPoint : ∀ᵐ x ∂volume,Tendsto (fun n=>(r n).f x) atTop (𝓝 (r0.f x)) ∧
      Tendsto (fun n=>(s n).f x) atTop (𝓝 (r0.f x)))
    (B : ℕ→ActualPhysicalRootApprox d) (hB : ∀ n,(B n).df=actualBGraphJet (min (1/2) (Real.sqrt (E n))) (r n) (s n))
    (j : J)
    (hR : Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (C : ℝ) (hSBound : ∀ n,(∫ x,((s n).df j x)^2)≤C)
    (hRS : ∀ n,(∫ x,((s n).df j x-(r n).df j x)^2)≤(E n)^2) :
    Tendsto (fun n=>∫ x,((B n).df j x)^2) atTop (𝓝 0) := by
  let δ n := min (1/2:ℝ) (Real.sqrt (E n))
  have hδ n : 0<δ n := lt_min (by norm_num) (Real.sqrt_pos.mpr (hE n))
  have hδ1 n : δ n≤1 := (min_le_left _ _).trans (by norm_num)
  have hBranch n : ∀ᵐ x ∂volume,
      let b := slackB (δ n) ((r n).f x) ((s n).f x)
      ((s n).f x≤(r n).f x→(B n).df j x=δ n • (s n).df j x) ∧
      ((r n).f x<(s n).f x→(B n).df j x=((s n).f x/b) • ((s n).df j x-(r n).df j x)+
        (((s n).f x-(slackC (δ n))^2*(r n).f x)/b) • (r n).df j x) := by
    rw [hB n]
    simpa only [smul_eq_mul] using actual_B_graph_jet_branch (r n) (s n) (hr n) (hs n) (δ n) (hδ n) (hδ1 n) j
  have h := actual_residual_gradient_L2_vanishes volume E hE hEL (fun n=>(r n).f) (fun n=>(s n).f) r0.f
    (fun n=>(r n).df j) (fun n=>(s n).df j) (r0.df j) (fun n=>(B n).df j) hr hs hr0
    (fun n=>(r n).fMeasure) (fun n=>(s n).fMeasure) hPoint (actual_physical_root_jet_locality r0 j)
    (r0.dfMem j).aestronglyMeasurable (fun n=>((r n).dfMem j).aestronglyMeasurable)
    ((memLp_two_iff_integrable_sq_norm (r0.dfMem j).aestronglyMeasurable).mp (r0.dfMem j))
    (fun n=>(memLp_two_iff_integrable_sq_norm ((r n).dfMem j).aestronglyMeasurable).mp ((r n).dfMem j))
    (fun n=>(memLp_two_iff_integrable_sq_norm (((r n).dfMem j).sub (r0.dfMem j)).aestronglyMeasurable).mp (((r n).dfMem j).sub (r0.dfMem j)))
    (by simpa only [Real.norm_eq_abs,sq_abs] using hR)
    (fun n=>(memLp_two_iff_integrable_sq_norm ((s n).dfMem j).aestronglyMeasurable).mp ((s n).dfMem j)) C
    (by simpa only [Real.norm_eq_abs,sq_abs] using hSBound)
    (fun n=>(memLp_two_iff_integrable_sq_norm (((s n).dfMem j).sub ((r n).dfMem j)).aestronglyMeasurable).mp (((s n).dfMem j).sub ((r n).dfMem j)))
    (by simpa only [Real.norm_eq_abs,sq_abs] using hRS)
    (fun n=>(memLp_two_iff_integrable_sq_norm ((B n).dfMem j).aestronglyMeasurable).mp ((B n).dfMem j)) hBranch
  simpa only [Real.norm_eq_abs,sq_abs] using h

theorem actual_B_graph_gradient_diagonal_strong (r s : ℕ→ActualPhysicalRootApprox d) (r0 : ActualPhysicalRootApprox d)
    (E : ℕ→ℝ) (hE : ∀ n,0<E n) (hEL : Tendsto E atTop (𝓝 0))
    (hr : ∀ n x,0≤(r n).f x) (hs : ∀ n x,0≤(s n).f x) (hr0 : ∀ x,0≤r0.f x)
    (hSR : Tendsto (fun n=>∫ x,((r n).f x-r0.f x)^2) atTop (𝓝 0))
    (hSS : Tendsto (fun n=>∫ x,((s n).f x-r0.f x)^2) atTop (𝓝 0))
    (B : ℕ→ActualPhysicalRootApprox d) (hB : ∀ n,(B n).df=actualBGraphJet (min (1/2) (Real.sqrt (E n))) (r n) (s n))
    (j : J)
    (hR : Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (C : ℝ) (hSBound : ∀ n,(∫ x,((s n).df j x)^2)≤C)
    (hRS : ∀ n,(∫ x,((s n).df j x-(r n).df j x)^2)≤(E n)^2) :
    Tendsto (fun n=>∫ x,((B n).df j x)^2) atTop (𝓝 0) := by
  have hRI n := (memLp_two_iff_integrable_sq_norm (((r n).fMem).sub r0.fMem).aestronglyMeasurable).mp ((r n).fMem.sub r0.fMem)
  have hSI n := (memLp_two_iff_integrable_sq_norm (((s n).fMem).sub r0.fMem).aestronglyMeasurable).mp ((s n).fMem.sub r0.fMem)
  have hR' : Tendsto (fun n=>∫ x,‖(r n).f x-r0.f x‖^2) atTop (𝓝 0) := by simpa only [Real.norm_eq_abs,sq_abs] using hSR
  have hS' : Tendsto (fun n=>∫ x,‖(s n).f x-r0.f x‖^2) atTop (𝓝 0) := by simpa only [Real.norm_eq_abs,sq_abs] using hSS
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ks,hks,hRae⟩ := (actual_L2_error_tendstoInMeasure_without_limit_measurability volume (fun n=>(r (ns n)).f) r0.f
    (fun n=>hRI (ns n)) (hR'.comp hns)).exists_seq_tendsto_ae
  obtain ⟨ms,hms,hSae⟩ := (actual_L2_error_tendstoInMeasure_without_limit_measurability volume (fun n=>(s (ns (ks n))).f) r0.f
    (fun n=>hSI (ns (ks n))) ((hS'.comp hns).comp hks.tendsto_atTop)).exists_seq_tendsto_ae
  let idx n := ns (ks (ms n))
  have hidx : Tendsto idx atTop atTop := (hns.comp hks.tendsto_atTop).comp hms.tendsto_atTop
  have hPt : ∀ᵐ x ∂volume,Tendsto (fun n=>(r (idx n)).f x) atTop (𝓝 (r0.f x)) ∧
      Tendsto (fun n=>(s (idx n)).f x) atTop (𝓝 (r0.f x)) := by
    filter_upwards [hRae,hSae] with x hx hy
    exact ⟨hx.comp hms.tendsto_atTop,hy⟩
  refine ⟨fun n=>ks (ms n),?_⟩
  exact actual_B_graph_gradient_diagonal_ae (r ∘ idx) (s ∘ idx) r0 (E ∘ idx)
    (fun n=>hE (idx n)) (hEL.comp hidx) (fun n=>hr (idx n)) (fun n=>hs (idx n)) hr0 hPt
    (B ∘ idx) (fun n=>hB (idx n)) j (hR.comp hidx) C (fun n=>hSBound (idx n)) (fun n=>hRS (idx n))
#print axioms actual_B_graph_gradient_diagonal_ae
#print axioms actual_B_graph_gradient_diagonal_strong
end LiebFiniteSpinSewing
