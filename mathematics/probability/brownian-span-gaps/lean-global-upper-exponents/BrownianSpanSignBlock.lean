import BrownianSpanDyadic
open Set Filter Topology Finset
namespace BrownianSpan

def SignBlock (sgn b a : ℝ) (W : ℝ→ℝ) : Prop :=
  ∀ t ∈ Icc (b+a) (b+2*a), 0 < sgn*(W t-W b)

theorem sign_block_gives_lag {W : ℝ→ℝ} {sgn b a : ℝ}
    (hb : 0≤b) (hend : b+2*a≤1) (H : SignBlock sgn b a W)
    (h : Lag) (hh : 0<(h:ℝ)) (hha : (h:ℝ)≤a) :
    ∃ v∈lagSamples W h, 0<sgn*v := by
  let k : ℕ := ⌈a/(h:ℝ)⌉₊
  have hlo : a/(h:ℝ)≤(k:ℝ) := Nat.le_ceil _
  have hhi : (k:ℝ)<a/(h:ℝ)+1 := Nat.ceil_lt_add_one (div_nonneg (hh.le.trans hha) hh.le)
  have hk1 : a≤(k:ℝ)*(h:ℝ) := (div_le_iff₀ hh).1 hlo
  have hk2 : (k:ℝ)*(h:ℝ)≤2*a := by
    have H := mul_lt_mul_of_pos_right hhi hh
    rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at H
    linarith
  have hf : 0 < sgn*(W (b+(k:ℝ)*(h:ℝ))-W b) :=
    H _ ⟨by linarith,by linarith⟩
  let g (j : ℕ) := sgn * W (b+(j:ℝ)*(h:ℝ))
  have Hsum : 0<∑ j∈range k, (g (j+1)-g j) := by
    rw [Finset.sum_range_sub]
    dsimp [g]
    push_cast
    rw [zero_mul,add_zero,← mul_sub]
    exact hf
  obtain ⟨j,hj,hjpos⟩ : ∃ j ∈ range k, 0<g (j+1)-g j := by
    by_contra! hn
    exact (not_lt_of_ge (Finset.sum_nonpos hn)) Hsum
  have hjk : ((j:ℝ)+1) ≤ (k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)
  have hjend := mul_le_mul_of_nonneg_right hjk hh.le
  let t := b+(j:ℝ)*(h:ℝ)
  have ht : t∈startRange h := ⟨by dsimp [t]; positivity,by
    dsimp [t]
    change b+(j:ℝ)*(h:ℝ)≤1-(h:ℝ)
    nlinarith only [hk2,hjend,hend]⟩
  refine ⟨W (t+(h:ℝ))-W t,⟨t,ht,rfl⟩,?_⟩
  dsimp [g] at hjpos
  push_cast at hjpos
  have heq : b+((j:ℝ)+1)*(h:ℝ)=t+(h:ℝ) := by dsimp [t]; ring
  rwa [heq,← mul_sub] at hjpos

theorem opposite_blocks_small_lags {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit)
    {b c a : ℝ} (hb : 0≤b) (hc : 0≤c) (hb1 : b+2*a≤1) (hc1 : c+2*a≤1)
    (hp : SignBlock 1 b a W) (hn : SignBlock (-1) c a W) :
    ∀ h : Lag, (h:ℝ)≤a → h∈spanSet W := by
  intro h hh
  by_cases h0 : 0 < (h:ℝ)
  · obtain ⟨u,hu,hpu⟩ := sign_block_gives_lag hb hb1 hp h h0 hh
    obtain ⟨v,hv,hnv⟩ := sign_block_gives_lag hc hc1 hn h h0 hh
    simp at hpu hnv
    exact (span_iff_extrema hW h).2
      ⟨(csInf_le (lagSamples_compact hW h).bddBelow hv).trans hnv.le,
       hpu.le.trans (le_csSup (lagSamples_compact hW h).bddAbove hu)⟩
  · have hz : (h:ℝ)=0 := le_antisymm (le_of_not_gt h0) h.property.1
    exact ⟨0,⟨le_rfl,by simp [hz]⟩,by simp [hz]⟩

theorem small_lags_frontier_excluded {W : ℝ→ℝ} {a : ℝ}
    (hA : ∀ h : Lag, (h:ℝ)≤a → h∈spanSet W) {h : Lag}
    (hh : h∈frontier (spanSet W)) : a≤(h:ℝ) := by
  by_contra! hn
  have ho : IsOpen {h : Lag | (h:ℝ)<a} :=
    isOpen_lt continuous_subtype_val continuous_const
  have hs : {h : Lag | (h:ℝ)<a} ⊆ spanSet W := fun h hx => hA h (le_of_lt hx)
  exact hh.2 (interior_maximal hs ho hn)
end BrownianSpan
