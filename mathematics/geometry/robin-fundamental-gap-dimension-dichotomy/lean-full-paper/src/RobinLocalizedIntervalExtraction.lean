import RobinSublevelLimitInterval
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem localized_interval_extraction (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n) :
    ∃ (φ:ℕ→ℕ) (J:Set ℝ),StrictMono φ ∧ IsOpen J ∧ Convex ℝ J ∧ Ioo (-1/4:ℝ) (1/4)⊆J ∧
      (∀ a b,a∈J→b∈J→∃ A:ℝ,4≤A ∧ ∀ᶠ n in atTop,Icc a b⊆localizedSublevel (K (φ n)) (β (φ n)) (hβ (φ n)) A) ∧
      (∀ x∉closure J,∀ A:ℝ,∃ δ>0,∀ᶠ n in atTop,Disjoint (Metric.ball x δ) (localizedSublevel (K (φ n)) (β (φ n)) (hβ (φ n)) A)) := by
  let S (n k:ℕ):=localizedSublevel (K n) (β n) (hβ n) (k+4)
  have hCore (n k:ℕ):Icc (-1/4:ℝ) (1/4)⊆S n k:=localized_core_sublevel (K n) (hβ n) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  let B (k:ℕ):ℝ:=16*(k+4)
  have hB (n k:ℕ):S n k⊆Icc (-B k) (B k):=by
    simpa only [S,B,neg_mul] using (localized_sublevel_bounded (K n) (hβ n) (A:=(k:ℝ)+4) (by linarith [Nat.cast_nonneg (α:=ℝ) k]))
  obtain ⟨φ,L,U,hφ,hLU,hL,hU⟩:=sublevel_endpoint_compact hCore hB
  let T (n k:ℕ):=S (φ n) k
  have hN (n k:ℕ):(T n k).Nonempty:=⟨0,hCore (φ n) k (by norm_num)⟩
  have hA (n k:ℕ):BddAbove (T n k):=⟨B k,fun x hx=>(hB (φ n) k hx).2⟩
  have hBB (n k:ℕ):BddBelow (T n k):=⟨-B k,fun x hx=>(hB (φ n) k hx).1⟩
  have hS (n k:ℕ):Convex ℝ (T n k):=localized_sublevel_convex (K (φ n)) (hβ (φ n)) _
  have hMon (n:ℕ):Monotone (T n):=by
    intro a b hab s hs
    exact ⟨hs.1,hs.2.trans (by exact_mod_cast Nat.add_le_add_right hab 4)⟩
  have hM:=nested_endpoint_interval hN hA hBB hMon hL hU
  let J:=endpointUnion L U
  have hJ:=endpoint_union_open_convex hM.1 hM.2
  refine ⟨φ,J,hφ,hJ.1,hJ.2,?_,?_,?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨0,(hLU 0).1.trans_lt hx.1,hx.2.trans_le (hLU 0).2⟩
  · intro a b ha hb
    obtain ⟨k,hk⟩:=sublevel_limit_compact_inside hN hA hBB hS hMon hL hU ha hb
    exact ⟨k+4,by linarith [Nat.cast_nonneg (α:=ℝ) k],hk⟩
  · intro x hx A
    obtain ⟨k,hk⟩:=exists_nat_gt A
    obtain ⟨δ,hδ,h⟩:=sublevel_limit_outside hN hA hBB (fun k=>by linarith [(hLU k).1,(hLU k).2]) hL hU hx k
    refine ⟨δ,hδ,h.mono fun n hn=>Disjoint.mono_right ?_ hn⟩
    intro s hs
    exact ⟨hs.1,hs.2.trans (by linarith)⟩
#print axioms localized_interval_extraction
end RobinFull
