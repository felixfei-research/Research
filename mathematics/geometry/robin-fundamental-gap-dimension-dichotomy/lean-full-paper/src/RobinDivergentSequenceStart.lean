import RobinDivergentSequence
import RobinBoundedThresholdNoGap
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 2500000
theorem divergent_sequence_of_gap_zero (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0≤β n)
    (hGap:Tendsto (fun n=>alignedPhysicalGap (K n) (β n)) atTop (𝓝 0)) : Nonempty DivergentSequence := by
  obtain ⟨φ,hφ,hThin,hν⟩:=aligned_gap_zero_divergent_subseq K β hβ hGap
  have hPos:∀ᶠ n in atTop,0<β (φ n):=by
    filter_upwards [hν.eventually_ge_atTop 1] with n hn
    by_contra! H
    have h0:β (φ n)=0:=le_antisymm H (hβ _)
    norm_num [sliceUnitMu,h0,evenRoot_zero] at hn
  obtain ⟨N,hN⟩:=eventually_atTop.mp hPos
  let ψ:ℕ→ℕ:=fun n=>φ (n+N)
  have hψ:StrictMono ψ:=hφ.comp (fun a b hab=>Nat.add_lt_add_right hab _)
  let L:=K∘ψ
  let γ:=β∘ψ
  have hγ (n:ℕ):0<γ n:=hN _ (by omega)
  have hThin':Tendsto (fun n=>alignedThickness (L n)) atTop (𝓝 0):=hThin.comp (tendsto_add_atTop_nat N)
  have hν':Tendsto (fun n=>alignedThreshold (L n) (γ n)) atTop atTop:=hν.comp (tendsto_add_atTop_nat N)
  obtain ⟨hρ,hνr⟩:=aligned_localization_scales L γ hγ hThin' hν'
  have hR:∀ᶠ n in atTop,alignedThickness (L n)≤alignedLocalizationRadius (L n) (γ n):=by
    filter_upwards [hρ.eventually_lt_const (by norm_num:0<(1:ℝ))] with n hn
    exact ((div_lt_iff₀ (aligned_localization_radius_pos (L n) (hγ n))).mp hn).le.trans_eq (one_mul _)
  obtain ⟨M,hM⟩:=eventually_atTop.mp (hR.and (hνr.eventually_ge_atTop 8))
  let χ:ℕ→ℕ:=fun n=>n+M
  have hχ:StrictMono χ:=fun a b hab=>Nat.add_lt_add_right hab _
  refine ⟨⟨L∘χ,γ∘χ,fun n=>hγ (χ n),fun n=>(hM (χ n) (by dsimp [χ];omega)).1,
    fun n=>(hM (χ n) (by dsimp [χ];omega)).2,hρ.comp hχ.tendsto_atTop,hνr.comp hχ.tendsto_atTop,?_⟩⟩
  exact hGap.comp ((hψ.comp hχ).tendsto_atTop)
#print axioms divergent_sequence_of_gap_zero
end RobinFull
