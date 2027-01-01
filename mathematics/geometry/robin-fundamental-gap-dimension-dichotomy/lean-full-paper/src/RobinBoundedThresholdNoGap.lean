import RobinBoundedThinNoGap
import RobinAlignedGapFlatSequence
import RobinBoundedThresholdScalar
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1300000
theorem bounded_threshold_no_gap_zero (D : ℕ→DiameterAlignedBody) (β : ℕ→ℝ)
    (hβ : ∀ n,0≤β n) {M : ℝ} (hM : 0≤M)
    (hMu : ∀ n,sliceUnitMu (β n) (alignedThickness (D n))≤M)
    (hThin : Tendsto (fun n=>alignedThickness (D n)) atTop (𝓝 0))
    (hGap : Tendsto (fun n=>alignedPhysicalGap (D n) (β n)) atTop (𝓝 0)) : False := by
  have H:=bounded_threshold_ratio_eventual β (fun n=>alignedThickness (D n)) M hβ
    (fun n=>(aligned_thickness_spec (D n)).2.1) hM hMu hThin
  obtain ⟨N,hN⟩:=eventually_atTop.mp H
  have hS:=tendsto_add_atTop_nat N
  exact bounded_thin_no_gap_zero (fun n=>D (n+N)) (fun n=>β (n+N)) (fun n=>hβ _) (M:=2*M)
    (by positivity) (fun n=>hN _ (by omega)) (hThin.comp hS) (hGap.comp hS)
theorem aligned_gap_zero_divergent_subseq (D : ℕ→DiameterAlignedBody) (β : ℕ→ℝ)
    (hβ : ∀ n,0≤β n) (hGap : Tendsto (fun n=>alignedPhysicalGap (D n) (β n)) atTop (𝓝 0)) :
    ∃ ψ : ℕ→ℕ,StrictMono ψ ∧ Tendsto (fun n=>alignedThickness (D (ψ n))) atTop (𝓝 0) ∧
      Tendsto (fun n=>sliceUnitMu (β (ψ n)) (alignedThickness (D (ψ n)))) atTop atTop := by
  obtain ⟨φ,hφ,hThin⟩:=aligned_gap_zero_thickness_subseq D β hβ hGap
  let T (n:ℕ):=sliceUnitMu (β (φ n)) (alignedThickness (D (φ n)))
  have hT (n:ℕ):0≤T n:=by unfold T sliceUnitMu; positivity
  rcases nonnegative_sequence_subseq_limit_or_infty T hT with ⟨m,γ,hγ,hLim⟩|hLim
  · have hEvent:∀ᶠ n in atTop,T (γ n)<max m 0+1:=hLim.eventually_lt_const (by linarith [le_max_left m 0])
    obtain ⟨N,hN⟩:=eventually_atTop.mp hEvent
    let ψ:=φ∘γ∘(fun n:ℕ=>n+N)
    have hψ:=hφ.comp (hγ.comp (show StrictMono (fun n:ℕ=>n+N) from fun a b hab=>Nat.add_lt_add_right hab _))
    exfalso
    exact bounded_threshold_no_gap_zero (D∘ψ) (β∘ψ) (fun n=>hβ _) (M:=max m 0+1) (by positivity)
      (fun n=>(hN (n+N) (by omega)).le) ((hThin.comp hγ.tendsto_atTop).comp (tendsto_add_atTop_nat N))
      (hGap.comp hψ.tendsto_atTop)
  · exact ⟨φ,hφ,hThin,hLim⟩
#print axioms bounded_threshold_no_gap_zero
#print axioms aligned_gap_zero_divergent_subseq
end RobinFull
