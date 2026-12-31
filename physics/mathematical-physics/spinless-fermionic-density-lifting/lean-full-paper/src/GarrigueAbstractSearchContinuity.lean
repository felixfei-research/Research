import GarrigueColumnNormTransfer
import Mathlib.Topology.Order.Basic

noncomputable section
open scoped Topology
open Filter Set
namespace GarrigueFull

theorem constrained_search_tendsto (S:ℕ→Set ℝ) (S₀:Set ℝ)
    (hne:∀ n,(S n).Nonempty) (hne₀:S₀.Nonempty)
    (hpos:∀ n,∀ e∈S n,0≤e) (hpos₀:∀ e∈S₀,0≤e)
    (hUpper:∀ e∈S₀,∃ u:ℕ→ℝ,(∀ n,u n∈S n) ∧ Tendsto u atTop (𝓝 e))
    (hLower:∀ (φ:ℕ→ℕ),StrictMono φ→∀ (B:ℝ),0≤B→∀ u:ℕ→ℝ,
      (∀ n,u n∈S (φ n))→(∀ n,u n≤B)→∃ e∈S₀,e≤B) :
    Tendsto (fun n=>sInf (S n)) atTop (𝓝 (sInf S₀)) := by
  have hb n:BddBelow (S n):=⟨0,hpos n⟩
  have hb₀:BddBelow S₀:=⟨0,hpos₀⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    by_contra hnot
    have hfreq:∃ᶠ n in atTop,sInf (S n)≤a:=by
      simpa only [not_lt] using (not_eventually.mp hnot)
    obtain ⟨φ,hφ,hφa⟩:=extraction_of_frequently_atTop hfreq
    let B:ℝ:=(a+sInf S₀)/2
    have haB:a<B:=by dsimp [B];linarith
    have hB₀:0≤B := by
      have hInf:0≤sInf (S (φ 0)):=le_csInf (hne _) (hpos _)
      linarith [hφa 0]
    have hBlt:B<sInf S₀:=by dsimp [B];linarith
    choose u hu hU using fun n=>exists_lt_of_csInf_lt (hne (φ n)) ((hφa n).trans_lt haB)
    obtain ⟨e,he,hE⟩:=hLower φ hφ B hB₀ u hu fun n=>(hU n).le
    exact (not_lt_of_ge ((csInf_le hb₀ he).trans hE)) hBlt
  · intro a ha
    obtain ⟨e,he,hea⟩:=exists_lt_of_csInf_lt hne₀ ha
    obtain ⟨u,hu,hU⟩:=hUpper e he
    filter_upwards [(hU.eventually (gt_mem_nhds hea))] with n hn
    exact (csInf_le (hb n) (hu n)).trans_lt hn

#print axioms constrained_search_tendsto
end GarrigueFull
