import LiebActualBJointValueStrong

/-! Actual B Cartesian jets equal the literal derivative through
min(r,s); the tie branch is legitimate because actual roots have
equal jets at their equality set. Joint strong positive-slack
continuity then follows from the true minimum jet strong limit. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

theorem actual_B_graph_jet_min_formula (r s : ActualPhysicalRootApprox d)
    (hr : ∀ x,0≤r.f x) (hs : ∀ x,0≤s.f x)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (j : J) :
    ∀ᵐ x ∂volume,actualBGraphJet δ r s j x=
      (s.f x/slackB δ (r.f x) (s.f x))*s.df j x-
      ((slackC δ)^2*min (r.f x) (s.f x)/slackB δ (r.f x) (s.f x))*actualPhysicalMinJet r s j x := by
  filter_upwards [actual_B_graph_jet_branch r s hr hs δ hδ hδ1 j,
    actual_root_equality_jet_locality r s j,actual_physical_root_jet_locality s j] with x hx he hLoc
  have hCS : (slackC δ)^2=1-δ^2 := Real.sq_sqrt (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)])
  by_cases h : r.f x<s.f x
  · rw [hx.2 h,min_eq_left h.le]
    simp only [actualPhysicalMinJet,if_neg (not_lt.mpr h.le)]
    ring
  · have hle : s.f x≤r.f x := le_of_not_gt h
    rw [hx.1 hle,min_eq_right hle]
    have hJet : actualPhysicalMinJet r s j x=s.df j x := by
      unfold actualPhysicalMinJet
      split_ifs with ht
      · rfl
      · exact he (le_antisymm (le_of_not_gt ht) hle)
    rw [hJet]
    by_cases hz : s.f x=0
    · simp [hz,hLoc hz]
    · have hb : slackB δ (r.f x) (s.f x)=δ*s.f x := by
        unfold slackB
        rw [min_eq_right hle,hCS]
        rw [show (s.f x)^2-(1-δ^2)*(s.f x)^2=(δ*s.f x)^2 by ring,Real.sqrt_sq (mul_nonneg hδ.le (hs x))]
      rw [hb,hCS]
      field_simp [hz,hδ.ne'] <;> ring

theorem actual_B_graph_jet_joint_strong_ae (r s : ℕ→ActualPhysicalRootApprox d)
    (r0 s0 : ActualPhysicalRootApprox d) (δ : ℕ→ℝ) (δ0 ε : ℝ)
    (hε : 0<ε) (hδ : Tendsto δ atTop (𝓝 δ0))
    (hδbd : ∀ n,ε≤δ n ∧ δ n≤1) (hδ0bd : ε≤δ0 ∧ δ0≤1)
    (hr : ∀ n x,0≤(r n).f x) (hs : ∀ n x,0≤(s n).f x)
    (hr0 : ∀ x,0≤r0.f x) (hs0 : ∀ x,0≤s0.f x)
    (hPoint : ∀ᵐ x ∂volume,Tendsto (fun n=>(r n).f x) atTop (𝓝 (r0.f x)) ∧
      Tendsto (fun n=>(s n).f x) atTop (𝓝 (s0.f x)))
    (j : J)
    (hR : Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hS : Tendsto (fun n=>∫ x,((s n).df j x-s0.df j x)^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(actualBGraphJet (δ n) (r n) (s n) j x-actualBGraphJet δ0 r0 s0 j x)^2) atTop (𝓝 0) := by
  let M n := actualPhysicalMinJet (r n) (s n) j
  let M0 := actualPhysicalMinJet r0 s0 j
  have hM n : MemLp (M n) 2 := actual_physical_min_jet_mem (r n) (s n) j
  have hM0 : MemLp M0 2 := actual_physical_min_jet_mem r0 s0 j
  have hMS := actual_physical_min_jet_strong_ae r s r0 s0 j hPoint hR hS
  have hLocal : ∀ᵐ x ∂volume,s0.f x=0→s0.df j x=0 ∧ M0 x=0 := by
    filter_upwards [actual_physical_root_jet_locality s0 j,actual_physical_min_jet_nodes r0 s0 hr0 hs0 j] with x hx hy hz
    refine ⟨hx hz,hy ?_⟩
    rw [hz,min_eq_right (hr0 x)]
  have h := actual_positive_B_gradient_L2_continuity volume (fun n=>(r n).f) (fun n=>(s n).f) r0.f s0.f δ δ0 ε
    hε hδ hδbd hδ0bd hr hs hr0 hs0 (fun n=>(r n).fMeasure) (fun n=>(s n).fMeasure) r0.fMeasure s0.fMeasure hPoint
    (fun n=>(s n).df j) M (s0.df j) M0 (fun n=>((s n).dfMem j).aestronglyMeasurable) (s0.dfMem j).aestronglyMeasurable
    (fun n=>(hM n).aestronglyMeasurable) hM0.aestronglyMeasurable
    (fun n=>(memLp_two_iff_integrable_sq_norm ((s n).dfMem j).aestronglyMeasurable).mp ((s n).dfMem j))
    ((memLp_two_iff_integrable_sq_norm (s0.dfMem j).aestronglyMeasurable).mp (s0.dfMem j))
    (fun n=>(memLp_two_iff_integrable_sq_norm (hM n).aestronglyMeasurable).mp (hM n))
    ((memLp_two_iff_integrable_sq_norm hM0.aestronglyMeasurable).mp hM0)
    (fun n=>(memLp_two_iff_integrable_sq_norm (((s n).dfMem j).sub (s0.dfMem j)).aestronglyMeasurable).mp (((s n).dfMem j).sub (s0.dfMem j)))
    (fun n=>(memLp_two_iff_integrable_sq_norm ((hM n).sub hM0).aestronglyMeasurable).mp ((hM n).sub hM0))
    (by simpa only [Real.norm_eq_abs,sq_abs] using hS) (by simpa only [Real.norm_eq_abs,sq_abs] using hMS) hLocal
  apply h.congr'
  filter_upwards [] with n
  apply integral_congr_ae
  filter_upwards [actual_B_graph_jet_min_formula (r n) (s n) (hr n) (hs n) (δ n) (hε.trans_le (hδbd n).1) (hδbd n).2 j,
    actual_B_graph_jet_min_formula r0 s0 hr0 hs0 δ0 (hε.trans_le hδ0bd.1) hδ0bd.2 j] with x hx hy
  simp only [Real.norm_eq_abs,sq_abs,smul_eq_mul,←hx,←hy,M,M0]
#print axioms actual_B_graph_jet_min_formula
#print axioms actual_B_graph_jet_joint_strong_ae
end LiebFiniteSpinSewing
