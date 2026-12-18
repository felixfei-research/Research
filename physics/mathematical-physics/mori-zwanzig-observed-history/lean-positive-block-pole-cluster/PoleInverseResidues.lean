import PoleResidueSum

noncomputable section
namespace MZPoleCluster
open Set Filter Metric Complex Function Matrix
open scoped BigOperators Topology Real Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "Mat" => Matrix I I ℂ

theorem inverse_residue_sum (F : ℂ→Mat) (c : ℂ) (r : ℝ) (hr : 0<r)
    (hf : ∀ z∈closedBall c r, ∀ i j, AnalyticAt ℂ (fun w => F w i j) z)
    (hn : ∀ z∈sphere c r, (F z).det≠0) :
    ∃ (S : Finset ℂ) (n : ℂ→ℕ) (v : ℂ→ℕ→Mat),
      (∀ z, z∈S ↔ z∈ball c r ∧ (F z).det=0) ∧
      (∀ z∈S, ∃ b : ℂ→Mat, AnalyticAt ℂ b z ∧
        ∀ᶠ w in 𝓝[≠] z, (F w)⁻¹ = principalPart z (n z) (v z) w + b w) ∧
      (∮ z in C(c,r), (F z)⁻¹) = (2*π*Complex.I:ℂ) •
        ∑ a ∈ S, if n a=0 then 0 else v a (n a-1) := by
  let G := fun z => (F z).det
  have hG : AnalyticOnNhd ℂ G (closedBall c r) := fun z hz => analytic_det_entries (hf z hz)
  classical
  let B := closedBall c r
  let D := MeromorphicOn.divisor G B
  have dF : D.support.Finite := D.finiteSupport (isCompact_closedBall c r)
  let s := dF.toFinset
  have hd (z : ℂ) : 0≤D z := (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hG) z
  have horder : ∀ z : B, meromorphicOrderAt G z ≠ ⊤ := by
    have hball : IsConnected B := ⟨⟨c,mem_closedBall_self hr.le⟩,
      (convex_closedBall c r).isPreconnected⟩
    apply (hG.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall hball).mp
    let w : ℂ := c+(r:ℂ)
    have hw : w∈sphere c r := by
      rw [mem_sphere,dist_eq_norm]
      simpa [w,abs_of_pos hr] using (show ‖(r:ℂ)‖ = r by simp [abs_of_pos hr])
    have H := hG w (sphere_subset_closedBall hw)
    refine ⟨⟨w,sphere_subset_closedBall hw⟩,?_⟩
    rw [H.meromorphicOrderAt_eq, H.analyticOrderAt_eq_zero.mpr (hn w hw)]
    simp
  have hInside : ∀ z∈s, z∈ball c r := by
    intro z hz
    have hzS : z∈D.support := dF.mem_toFinset.mp hz
    have hzB := D.supportWithinDomain hzS
    rw [mem_ball]
    refine lt_of_le_of_ne (mem_closedBall.mp hzB) fun hdist => ?_
    have hD : D z = 0 := by
      have A := hG z hzB
      have Z := A.analyticOrderAt_eq_zero.mpr (hn z (mem_sphere.mpr hdist))
      unfold D
      rw [MeromorphicOn.divisor_apply hG.meromorphicOn hzB,A.meromorphicOrderAt_eq,Z]
      simp
    exact hzS hD
  have cert (z : ℂ) : z∈s ↔ z∈ball c r ∧ G z=0 := by
    constructor
    · intro hz
      have hB := ball_subset_closedBall (hInside z hz)
      refine ⟨hInside z hz,?_⟩
      by_contra hn'
      have D0 : D z=0 := by
        unfold D
        rw [MeromorphicOn.divisor_apply hG.meromorphicOn hB,(hG z hB).meromorphicOrderAt_eq,
          (hG z hB).analyticOrderAt_eq_zero.mpr hn']
        simp
      exact (dF.mem_toFinset.mp hz) D0
    · rintro ⟨hz,hZ⟩
      have hB := ball_subset_closedBall hz
      apply dF.mem_toFinset.mpr
      change D z ≠ 0
      have H := horder ⟨z,hB⟩
      rw [(hG z hB).meromorphicOrderAt_eq] at H
      have HT : analyticOrderAt G z ≠ ⊤ := by
        intro h
        simp [h] at H
      obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp HT
      have k0 : k≠0 := fun h => (hG z hB).analyticOrderAt_eq_zero.mp (by simpa [h] using hk.symm) hZ
      unfold D
      rw [MeromorphicOn.divisor_apply hG.meromorphicOn hB,(hG z hB).meromorphicOrderAt_eq,← hk]
      simpa using k0
  have hAdj {z : ℂ} (hz : z∈closedBall c r) : AnalyticAt ℂ (fun w => (F w).adjugate) z :=
    matrix_analyticOnNhd_from_entries (fun w hw i j => MZResidue.analytic_adjugate (hf w hw) i j) z hz
  have hgood (z : ℂ) (hz : z∈closedBall c r) (hns : z∉s) : G z≠0 := by
    intro hZ
    by_cases he : z∈sphere c r
    · exact hn z he hZ
    · exact hns ((cert z).2 ⟨lt_of_le_of_ne (mem_closedBall.mp hz) (fun h => he (mem_sphere.mpr h)),hZ⟩)
  have eqInv : (fun z => (F z)⁻¹) = fun z => (G z)⁻¹ • (F z).adjugate := by
    funext z
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
  obtain ⟨n,v,h1,h2⟩ := finite_residue_sum (fun z => (F z)⁻¹) c r hr s hInside
    (fun z hz hs => by rw [eqInv]; exact ((hG z hz).fun_inv (hgood z hz hs)).smul (hAdj hz))
    (fun z hz => by
      have hB := ball_subset_closedBall (hInside z hz)
      rw [eqInv]
      exact ((hG z hB).meromorphicAt.inv).smul ((hAdj hB).meromorphicAt))
  exact ⟨s,n,v,cert,h1,h2⟩

#print axioms inverse_residue_sum
end MZPoleCluster
