import LiebActualBJointGradientStrong

/-! Joint strong continuity of the actual positive-slack B Dirichlet
root graph, for arbitrary strongly convergent supported nonnegative
root graphs and positive limiting slack. The a.e. hypotheses of the
previous strong value and jet lemmas are derived by subsequences. -/
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

theorem actual_root_pair_pointwise_subsequence (r s : ℕ→ActualPhysicalRootApprox d)
    (r0 s0 : ActualPhysicalRootApprox d)
    (hR : Tendsto (fun n=>∫ x,((r n).f x-r0.f x)^2) atTop (𝓝 0))
    (hS : Tendsto (fun n=>∫ x,((s n).f x-s0.f x)^2) atTop (𝓝 0))
    (ns : ℕ→ℕ) (hns : Tendsto ns atTop atTop) :
    ∃ ms : ℕ→ℕ,Tendsto ms atTop atTop ∧
      ∀ᵐ x ∂volume,Tendsto (fun n=>(r (ns (ms n))).f x) atTop (𝓝 (r0.f x)) ∧
         Tendsto (fun n=>(s (ns (ms n))).f x) atTop (𝓝 (s0.f x)) := by
  have hRI n := (memLp_two_iff_integrable_sq_norm ((r n).fMem.sub r0.fMem).aestronglyMeasurable).mp ((r n).fMem.sub r0.fMem)
  have hSI n := (memLp_two_iff_integrable_sq_norm ((s n).fMem.sub s0.fMem).aestronglyMeasurable).mp ((s n).fMem.sub s0.fMem)
  have hR' : Tendsto (fun n=>∫ x,‖(r n).f x-r0.f x‖^2) atTop (𝓝 0) := by simpa only [Real.norm_eq_abs,sq_abs] using hR
  have hS' : Tendsto (fun n=>∫ x,‖(s n).f x-s0.f x‖^2) atTop (𝓝 0) := by simpa only [Real.norm_eq_abs,sq_abs] using hS
  obtain ⟨ks,hks,hRae⟩ := (actual_L2_error_tendstoInMeasure_without_limit_measurability volume (fun n=>(r (ns n)).f) r0.f
    (fun n=>hRI (ns n)) (hR'.comp hns)).exists_seq_tendsto_ae
  obtain ⟨ms,hms,hSae⟩ := (actual_L2_error_tendstoInMeasure_without_limit_measurability volume (fun n=>(s (ns (ks n))).f) s0.f
    (fun n=>hSI (ns (ks n))) ((hS'.comp hns).comp hks.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨fun n=>ks (ms n),hks.tendsto_atTop.comp hms.tendsto_atTop,?_⟩
  filter_upwards [hRae,hSae] with x hx hy
  exact ⟨hx.comp hms.tendsto_atTop,hy⟩

theorem actual_slack_B_joint_Dirichlet_graph (Ω : Set E)
    (r s : ℕ→ActualPhysicalRootApprox d) (r0 s0 : ActualPhysicalRootApprox d)
    (hRS : ∀ n,ActualRootDirichletSupported Ω (r n) ∧ ActualRootDirichletSupported Ω (s n))
    (hRS0 : ActualRootDirichletSupported Ω r0 ∧ ActualRootDirichletSupported Ω s0)
    (hr : ∀ n x,0≤(r n).f x) (hs : ∀ n x,0≤(s n).f x) (hr0 : ∀ x,0≤r0.f x) (hs0 : ∀ x,0≤s0.f x)
    (δ : ℕ→ℝ) (δ0 ε : ℝ) (hε : 0<ε) (hδ : Tendsto δ atTop (𝓝 δ0))
    (hδb : ∀ n,ε≤δ n ∧ δ n≤1) (hδ0 : ε≤δ0 ∧ δ0≤1)
    (hRf : Tendsto (fun n=>∫ x,((r n).f x-r0.f x)^2) atTop (𝓝 0))
    (hSf : Tendsto (fun n=>∫ x,((s n).f x-s0.f x)^2) atTop (𝓝 0))
    (hRj : ∀ j,Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hSj : ∀ j,Tendsto (fun n=>∫ x,((s n).df j x-s0.df j x)^2) atTop (𝓝 0)) :
    ∃ B : ℕ→ActualPhysicalRootApprox d,∃ B0 : ActualPhysicalRootApprox d,
      (∀ n,ActualRootDirichletSupported Ω (B n) ∧ (B n).f=(fun x=>slackB (δ n) ((r n).f x) ((s n).f x)) ∧
        (B n).df=actualBGraphJet (δ n) (r n) (s n)) ∧
      (ActualRootDirichletSupported Ω B0 ∧ B0.f=(fun x=>slackB δ0 (r0.f x) (s0.f x)) ∧ B0.df=actualBGraphJet δ0 r0 s0) ∧
      Tendsto (fun n=>∫ x,((B n).f x-B0.f x)^2) atTop (𝓝 0) ∧
      ∀ j,Tendsto (fun n=>∫ x,((B n).df j x-B0.df j x)^2) atTop (𝓝 0) := by
  choose B hB hBf hBj using fun n=>actual_slack_B_root_Dirichlet_graph Ω (r n) (s n) (hRS n).1 (hRS n).2
    (hr n) (hs n) (δ n) (hε.trans_le (hδb n).1) (hδb n).2
  obtain ⟨B0,hB0,hB0f,hB0j⟩ := actual_slack_B_root_Dirichlet_graph Ω r0 s0 hRS0.1 hRS0.2 hr0 hs0 δ0
    (hε.trans_le hδ0.1) hδ0.2
  refine ⟨B,B0,fun n=>⟨hB n,hBf n,hBj n⟩,⟨hB0,hB0f,hB0j⟩,?_,?_⟩
  · apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms,hms,hPt⟩ := actual_root_pair_pointwise_subsequence r s r0 s0 hRf hSf ns hns
    let ix n := ns (ms n)
    have hi : Tendsto ix atTop atTop := hns.comp hms
    refine ⟨ms,?_⟩
    have h := actual_slack_B_joint_value_strong_ae (fun n=>r (ix n)) (fun n=>s (ix n)) r0 s0 (fun n=>δ (ix n)) δ0
      (fun n=>hr (ix n)) (fun n=>hs (ix n)) hr0 hs0 (hδ.comp hi)
      (fun n=>⟨hε.le.trans (hδb (ix n)).1,(hδb (ix n)).2⟩) ⟨hε.le.trans hδ0.1,hδ0.2⟩ hPt (hSf.comp hi)
    simpa only [Function.comp_apply,hBf,hB0f,ix] using h
  · intro j
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms,hms,hPt⟩ := actual_root_pair_pointwise_subsequence r s r0 s0 hRf hSf ns hns
    let ix n := ns (ms n)
    have hi : Tendsto ix atTop atTop := hns.comp hms
    refine ⟨ms,?_⟩
    have h := actual_B_graph_jet_joint_strong_ae (fun n=>r (ix n)) (fun n=>s (ix n)) r0 s0 (fun n=>δ (ix n)) δ0 ε
      hε (hδ.comp hi) (fun n=>hδb (ix n)) hδ0 (fun n=>hr (ix n)) (fun n=>hs (ix n)) hr0 hs0 hPt j
      ((hRj j).comp hi) ((hSj j).comp hi)
    simpa only [Function.comp_apply,hBj,hB0j,ix] using h

#print axioms actual_root_pair_pointwise_subsequence
#print axioms actual_slack_B_joint_Dirichlet_graph
end LiebFiniteSpinSewing
