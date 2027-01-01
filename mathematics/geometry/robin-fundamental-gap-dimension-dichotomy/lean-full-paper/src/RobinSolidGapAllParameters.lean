import RobinSolidGapContradiction
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
set_option maxHeartbeats 800000
theorem nonnegative_sequence_subseq_limit_or_infty (β : ℕ→ℝ) (h0 : ∀ n,0≤β n) :
    (∃ (b : ℝ) (φ : ℕ→ℕ),StrictMono φ∧ Tendsto (β∘φ) atTop (𝓝 b)) ∨ Tendsto β atTop atTop := by
  by_cases h : Tendsto β atTop atTop
  · exact Or.inr h
  · left
    rw [Filter.tendsto_atTop] at h
    push_neg at h
    obtain ⟨B,hB⟩:=h
    have hF : ∃ᶠ n in atTop,β n<B := by simpa only [Filter.Frequently,not_lt] using hB
    have H : ∃ᶠ n in atTop,β n∈Icc (0:ℝ) B := hF.mono fun n hn=>⟨h0 n,hn.le⟩
    obtain ⟨b,hb,φ,hφ,hlim⟩:=isCompact_Icc.tendsto_subseq' H
    exact ⟨b,φ,hφ,hlim⟩
theorem robin_solid_gap_not_zero_all (A : Region 2) (D : ℕ→Region 2) (K : Region 2)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    {c : Point 2} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier) (hb₀ : ball c r⊆K.carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R) (hRadius₀ : ∀ z∈K.carrier,‖z-c‖≤R)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    {β : ℕ→ℝ} (hβ0 : ∀ n,0≤β n)
    (hGap : Tendsto (fun n=>robinEigenvalue (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion 2) (β n) 1-
      robinEigenvalue (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion 2) (β n) 0) atTop (𝓝 0)) : False := by
  rcases nonnegative_sequence_subseq_limit_or_infty β hβ0 with ⟨b,φ,hφ,hβ⟩|hβ
  · exact robin_solid_gap_not_zero_finite A (D∘φ) K (fun n=>hDA (φ n)) hKA hr hR
      (fun n=>hb (φ n)) hb₀ (fun n=>hRadius (φ n)) hRadius₀ (h.comp hφ.tendsto_atTop)
      hβ (fun n=>hβ0 (φ n)) (hGap.comp hφ.tendsto_atTop)
  · exact robin_solid_gap_not_zero_infty A D K hDA hKA hr hR hb hb₀ hRadius hRadius₀ h hβ hβ0 hGap
#print axioms nonnegative_sequence_subseq_limit_or_infty
#print axioms robin_solid_gap_not_zero_all
end RobinFull
