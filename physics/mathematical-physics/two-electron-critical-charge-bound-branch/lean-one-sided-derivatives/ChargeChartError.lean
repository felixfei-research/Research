import ChargePhysicalChart
open Set Metric Filter Topology
namespace CriticalChargeJets
variable {X H : Type*} [AddCommGroup X] [Module ℂ X]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Nontrivial H]

namespace ChargeSpectralFrame

theorem value_analytic {J A W : X→ₗ[ℂ] H} {u₀ E ε a η M L₀ D₀}
    (S : ChargeSpectralFrame J A W u₀ E ε a η M L₀ D₀)
    (hnear : ∀ z∈closedBall (ε:ℂ) (η*ε), ‖S.moment 0 z-S.base‖<1) :
    AnalyticOnNhd ℂ S.value (closedBall (ε:ℂ) (η*ε)) := by
  let L : (H→L[ℂ] H)→L[ℂ] ℂ := S.ℓ.comp (ContinuousLinearMap.apply ℂ H S.φ)
  have h (j : ℕ) (hj : j≤1) :
      AnalyticOnNhd ℂ (fun z=>S.ℓ (S.moment j z S.φ)) (closedBall (ε:ℂ) (η*ε)) := by
    intro z hz
    have hL : AnalyticAt ℂ L (S.moment j z) := L.analyticAt _
    change AnalyticAt ℂ (L ∘ S.moment j) z
    exact AnalyticAt.comp hL (S.analyticMoments j hj z hz)
  intro z hz
  exact (h 1 le_rfl z hz).div (h 0 (by norm_num) z hz) (S.rank_value hz (hnear z hz)).1

theorem value_real_matches {J A W : X→ₗ[ℂ] H} {u₀ E ε a η M L₀ D₀}
    (S : ChargeSpectralFrame J A W u₀ E ε a η M L₀ D₀)
    (hε : 0<ε) (hη : 0<η)
    (hnear : ∀ z∈closedBall (ε:ℂ) (η*ε), ‖S.moment 0 z-S.base‖<1) :
    (fun x : ℝ => (S.value (x:ℂ)).re) =ᶠ[𝓝 ε] E := by
  have hh : ∀ᶠ x : ℝ in 𝓝 ε, (x:ℂ)∈closedBall (ε:ℂ) (η*ε) := by
    exact (Complex.continuous_ofReal.continuousAt.eventually
      (closedBall_mem_nhds _ (mul_pos hη hε)))
  filter_upwards [S.actualRealMode,hh] with x hx hz
  obtain ⟨y,hy,hP,hT⟩ := hx
  have h := (S.rank_value hz (hnear _ hz)).2 y
  change S.moment 0 (x:ℂ) y = y at hP
  change S.moment 1 (x:ℂ) y = (E x : ℂ) • y at hT
  rw [hT,hP] at h
  have he : S.value (x:ℂ) = (E x : ℂ) := by
    have hzero : ((E x:ℂ)-S.value (x:ℂ)) • y=0 := by rw [sub_smul,h,sub_self]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 hzero).resolve_right hy)).symm
  simp [he]

theorem value_error {J A W : X→ₗ[ℂ] H} {u E ε a η M L₀ D₀}
    (S : ChargeSpectralFrame J A W (u 0) E ε a η M L₀ D₀)
    (hR : 0≤a*ε) (hU : ‖J (u 0)‖≤1) (e : ℕ→ℂ) (n : ℕ)
    {z : ℂ} (hz : z∈closedBall (ε:ℂ) (η*ε)) (hnear : ‖S.moment 0 z-S.base‖≤1/8)
    {K B : ℝ} (hQ : ‖J (Quasimode.U u z n)-J (u 0)‖≤K*‖z‖)
    (hsmall : K*‖z‖≤1/16)
    (hRz : ‖A (Quasimode.U u z n)+z • W (Quasimode.U u z n)-
          Quasimode.Λ e z n • J (Quasimode.U u z n)‖ ≤ B*‖z‖^(n+1)) :
    ‖S.value z-Quasimode.Λ e z n‖≤ (8*B)*‖z‖^(n+1) := by
  have hP : ‖S.moment 0 z‖≤2 := by
    have ht := norm_le_insert' (S.moment 0 z) S.base
    have hh : ‖S.base‖≤1 := S.baseNorm
    linarith
  have hO := quasimode_projection_overlap J u n hU S.baseOverlap hnear hP hQ hsmall
  exact complex_bound_from_actual_projection J A W u e n _ _ z _
    (S.rank_value hz (by linarith)).2 (S.moment_identity hz hR) hP hO hRz
end ChargeSpectralFrame
end CriticalChargeJets
