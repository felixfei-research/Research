import LifshitzUnfolding
open Set Filter Topology MeasureTheory
open scoped Topology ENNReal BigOperators
namespace LifshitzEnergy

/-- Original direct-sum bookkeeping on the good event of Part V §7.
The comparison is one-sided and the upper input is the min-max trial
space bound before using a particular block or comparing consecutive
true levels. -/
structure GoodOrderedSpectrum {ι : Type*}
    (B : Finset ι) (m : ι→ℝ) (shifted E : ℕ→ℝ) (F₁ F₂ η σ : ℝ)
    (src : ℕ→ι) : Prop where
  shift_small : 0≤η ∧ η<σ
  cut_gap : σ≤F₂-F₁
  shift_mono : Monotone shifted
  energy_mono : Monotone E
  lower : ∀ j,shifted j≤E j
  block_of_low : ∀ j,shifted j≤F₂→src j∈B ∧ shifted j=m (src j)-η
  distinct_blocks : ∀ {j k},j≠k→shifted j≤F₂→shifted k≤F₂→src j≠src k
  all_low_blocks : ∀ p∈B,m p-η≤F₁→∃ j,shifted j≤F₁ ∧ src j=p
  separated : ∀ p∈B,∀ q∈B,p≠q→m p-η≤F₂→m q-η≤F₂→2*σ < |m p-m q|
  minmax_trial : ∀ j,shifted j≤F₁→∀ a : ℝ,(∀ i≤j,m (src i)≤a)→E j≤a

lemma actual_minmax_ordered_match {ι : Type*}
    {B : Finset ι} {m : ι→ℝ} {shifted E : ℕ→ℝ} {F₁ F₂ η σ : ℝ} {src : ℕ→ι}
    (H : GoodOrderedSpectrum B m shifted E F₁ F₂ η σ src) {j : ℕ} (hj : shifted j≤F₁) :
    src j∈B ∧ m (src j)-η≤E j ∧ E j≤m (src j) ∧ E j<E (j+1) := by
  have hσ : 0<σ := H.shift_small.1.trans_lt H.shift_small.2
  have hF : F₁≤F₂ := by linarith [H.cut_gap]
  have hs := H.block_of_low j (hj.trans hF)
  have hU : E j≤m (src j) := H.minmax_trial j hj _ (fun i hi=>by
    have hm := H.shift_mono hi
    have eq := (H.block_of_low i (hm.trans (hj.trans hF))).2
    rw [eq,hs.2] at hm
    linarith)
  refine ⟨hs.1,by rw [←hs.2]; exact H.lower j,hU,?_⟩
  have hd : shifted j+σ≤shifted (j+1) := by
    by_cases hh : shifted (j+1)≤F₂
    · have hnext := H.block_of_low (j+1) hh
      have hn : m (src j)≤m (src (j+1)) := by
        have hm := H.shift_mono (Nat.le_succ j)
        rw [hs.2,hnext.2] at hm; linarith
      have hb := H.separated _ hs.1 _ hnext.1
        (H.distinct_blocks (show j≠j+1 by omega) (hj.trans hF) hh) (hs.2 ▸ hj.trans hF) (hnext.2 ▸ hh)
      rw [abs_of_nonpos (sub_nonpos.mpr hn)] at hb
      rw [hs.2,hnext.2]
      linarith
    · linarith [H.cut_gap]
  exact hU.trans_lt (lt_of_lt_of_le (show m (src j)<shifted j+σ by rw [hs.2]; linarith [H.shift_small.2])
    (hd.trans (H.lower (j+1))))

lemma ordered_low_index_bound {ι : Type*}
    {B : Finset ι} {m : ι→ℝ} {shifted E : ℕ→ℝ} {F₁ F₂ η σ : ℝ} {src : ℕ→ι}
    (H : GoodOrderedSpectrum B m shifted E F₁ F₂ η σ src) {j : ℕ} (hj : shifted j≤F₁) :
    j<B.card := by
  classical
  have hF : F₁≤F₂ := by linarith [H.cut_gap,H.shift_small.1,H.shift_small.2]
  have hR (i : ℕ) (hi : i∈Finset.range (j+1)) : shifted i≤F₂ :=
    (H.shift_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans (hj.trans hF)
  have hSub : (Finset.range (j+1)).image src⊆B := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i,hi,rfl⟩
    exact (H.block_of_low i (hR i hi)).1
  have h := Finset.card_le_card hSub
  rw [Finset.card_image_of_injOn (fun i hi k hk heq=>not_not.mp
    (fun hne=>H.distinct_blocks hne (hR i hi) (hR k hk) heq)),Finset.card_range] at h
  exact h

/-- Eq. (19) applied to the exact Eq. (20) pair. -/
lemma ordered_true_unfolded_error {ι : Type*}
    {B : Finset ι} {m : ι→ℝ} {shifted E : ℕ→ℝ} {F₁ F₂ η σ : ℝ} {src : ℕ→ι}
    (H : GoodOrderedSpectrum B m shifted E F₁ F₂ η σ src)
    {N : ℝ→ℝ} (hN : Monotone N) {V δ : ℝ} (hV : 0≤V)
    (hMod : ∀ e≤F₁,V*(N (e+2*σ)-N (e-2*σ))≤δ) {j : ℕ} (hj : shifted j≤F₁) :
    |unfolded N V (E j)-unfolded N V (m (src j))|≤δ := by
  obtain ⟨_,hl,hu,_⟩ := actual_minmax_ordered_match H hj
  have heq := (H.block_of_low j (hj.trans (by linarith [H.cut_gap,H.shift_small.1,H.shift_small.2]))).2
  have hσ : 0<σ := H.shift_small.1.trans_lt H.shift_small.2
  unfold unfolded
  rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left (hN hu) hV))]
  have ha := hN (show m (src j)≤shifted j+2*σ by rw [heq]; linarith [H.shift_small.2])
  have hb := hN (show shifted j-2*σ≤E j by rw [heq]; linarith)
  exact (show _ ≤ V*(N (shifted j+2*σ)-N (shifted j-2*σ)) by
    rw [←mul_sub]
    linarith only [mul_le_mul_of_nonneg_left (sub_le_sub ha hb) hV]).trans (hMod _ hj)

end LifshitzEnergy
