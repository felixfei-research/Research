import RobinLocalizedSublevels
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem sublevel_endpoint_compact {S : ℕ→ℕ→Set ℝ} {B : ℕ→ℝ}
    (hCore : ∀ n k,Icc (-1/4:ℝ) (1/4)⊆S n k)
    (hB : ∀ n k,S n k⊆Icc (-B k) (B k)) :
    ∃ (φ : ℕ→ℕ) (L U : ℕ→ℝ),StrictMono φ ∧
      (∀ k,L k≤ -1/4 ∧ 1/4≤U k) ∧
      (∀ k,Tendsto (fun n=>sInf (S (φ n) k)) atTop (𝓝 (L k))) ∧
      ∀ k,Tendsto (fun n=>sSup (S (φ n) k)) atTop (𝓝 (U k)) := by
  have hN (n k:ℕ):(S n k).Nonempty:=⟨0,hCore n k (by norm_num)⟩
  have hBA (n k:ℕ):BddAbove (S n k):=⟨B k,fun x hx=>(hB n k hx).2⟩
  have hBB (n k:ℕ):BddBelow (S n k):=⟨-B k,fun x hx=>(hB n k hx).1⟩
  let f (n k:ℕ):= (sInf (S n k),sSup (S n k))
  let D (k:ℕ):=Icc (-B k) (-1/4) ×ˢ Icc (1/4) (B k)
  have hF (n:ℕ): ∀ k,f n k∈D k := fun k=>⟨⟨le_csInf (hN n k) (fun x hx=>(hB n k hx).1),
    csInf_le (hBB n k) (hCore n k (by norm_num))⟩,⟨le_csSup (hBA n k) (hCore n k (by norm_num)),
    csSup_le (hN n k) (fun x hx=>(hB n k hx).2)⟩⟩
  have hK : IsCompact {g : ℕ→ℝ×ℝ|∀ k,g k∈D k}:=isCompact_pi_infinite (fun _=>isCompact_Icc.prod isCompact_Icc)
  obtain ⟨g,hg,φ,hφ,hLim⟩:=hK.tendsto_subseq hF
  have H (k:ℕ): Tendsto (fun n=>f (φ n) k) atTop (𝓝 (g k)):=(tendsto_pi_nhds.mp hLim) k
  exact ⟨φ,fun k=>(g k).1,fun k=>(g k).2,hφ,fun k=>⟨(hg k).1.2,(hg k).2.1⟩,
    fun k=>by simpa [f] using continuous_fst.continuousAt.tendsto.comp (H k),fun k=>by simpa [f] using continuous_snd.continuousAt.tendsto.comp (H k)⟩
theorem convex_interval_interior_between_inf_sup {S : Set ℝ} (hS : Convex ℝ S)
    (hN:S.Nonempty) (hB:BddBelow S) (hA:BddAbove S) {x : ℝ}
    (hx:sInf S<x) (hx':x<sSup S) : x∈S := by
  obtain ⟨a,ha,hax⟩:=exists_lt_of_csInf_lt hN hx
  obtain ⟨b,hb,hxb⟩:=exists_lt_of_lt_csSup hN hx'
  exact hS.ordConnected.out ha hb ⟨hax.le,hxb.le⟩
theorem sublevel_interval_eventually_inside {S : ℕ→Set ℝ} (hS : ∀ n,Convex ℝ (S n))
    (hN:∀ n,(S n).Nonempty) (hB:∀ n,BddBelow (S n)) (hA:∀ n,BddAbove (S n))
    {L U a b : ℝ} (hL:Tendsto (fun n=>sInf (S n)) atTop (𝓝 L))
    (hU:Tendsto (fun n=>sSup (S n)) atTop (𝓝 U))
    (ha:L<a) (hb:b<U) :
    ∀ᶠ n in atTop,Icc a b⊆S n := by
  filter_upwards [hL.eventually_lt_const ha,hU.eventually_const_lt hb] with n hn hn'
  intro x hx
  exact convex_interval_interior_between_inf_sup (hS n) (hN n) (hB n) (hA n) (hn.trans_le hx.1) (hx.2.trans_lt hn')
#print axioms sublevel_endpoint_compact
#print axioms convex_interval_interior_between_inf_sup
#print axioms sublevel_interval_eventually_inside
end RobinFull
