import LifshitzMarkedBlock
open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators NNReal
namespace LifshitzEnergy

def avoidsBoxFaces {d : ℕ} (eps : ℝ) (lo hi x : Fin d→ℝ) : Prop :=
  ∀ i,avoidsBoundary eps (lo i) (x i) ∧ avoidsBoundary eps (hi i) (x i)

lemma spatial_box_match {d : ℕ} {eps δ : ℝ} (hd : δ<eps)
    {lo hi x z : Fin d→ℝ} (hFaces : avoidsBoxFaces eps lo hi x) (hErr : ∀ i,|z i-x i|≤δ) :
    z∈spatialBox lo hi↔x∈spatialBox lo hi := by
  constructor
  · intro hz i
    exact (window_inequality_same hd (hFaces i).1 (hFaces i).2 (hErr i)).mp (hz i)
  · intro hx i
    exact (window_inequality_same hd (hFaces i).1 (hFaces i).2 (hErr i)).mpr (hx i)

lemma zero_marked_above_all {κ : Type*} {d : ℕ} (J : Finset κ) (a b : κ→ℝ)
    (lo hi : κ→Fin d→ℝ) (t : κ→ℝ) {x : ℝ} (z : Fin d→ℝ)
    (h : ∀ j∈J,b j<x) : markedTest J a b lo hi t x z=0 :=
  Finset.sum_eq_zero fun j hj=>indicator_of_notMem (fun hx=>not_lt_of_ge hx.1.2 (h j hj)) _

theorem actual_ordered_marked_tests {ι κ : Type*} {d : ℕ}
    {B : Finset ι} {m : ι→ℝ} {shifted E : ℕ→ℝ} {F₁ F₂ η σ : ℝ} {src : ℕ→ι}
    (H : GoodOrderedSpectrum B m shifted E F₁ F₂ η σ src)
    {N : ℝ→ℝ} (hN : Monotone N) {V δ eps : ℝ} (hV : 0≤V) (heps : δ<eps)
    (hMod : ∀ e≤F₁,V*(N (e+2*σ)-N (e-2*σ))≤δ)
    (Z : ℕ→Fin d→ℝ) (boxMark : ι→Fin d→ℝ)
    (hMarks : ∀ j,shifted j≤F₁→∀ i,|Z j i-boxMark (src j) i|≤δ)
    (J : Finset κ) (a b : κ→ℝ) (lo hi : κ→Fin d→ℝ) (t : κ→ℝ)
    (hCut : ∀ j∈J,b j<unfolded N V F₁) (Q : ℝ) (hQ : ∀ j∈J,b j≤Q)
    (hBands : ∀ p∈B,∀ j∈J,avoidsBoundary eps (a j) (unfolded N V (m p)) ∧
      avoidsBoundary eps (b j) (unfolded N V (m p)))
    (hFaces : ∀ p∈B,unfolded N V (m p)≤Q+eps→∀ j∈J,avoidsBoxFaces eps (lo j) (hi j) (boxMark p)) :
    (∑' j,markedTest J a b lo hi t (unfolded N V (E j)) (Z j)) =
      ∑ p∈B,markedTest J a b lo hi t (unfolded N V (m p)) (boxMark p) := by
  classical
  let A := (Finset.range B.card).filter (fun j=>shifted j≤F₁)
  let L := B.filter (fun p=>m p-η≤F₁)
  have hA (j : ℕ) (hj : j∈A) : j∈Finset.range B.card ∧ shifted j≤F₁ :=
    Finset.mem_filter.mp hj
  have hL (p : ι) (hp : p∈L) : p∈B ∧ m p-η≤F₁ := Finset.mem_filter.mp hp
  have hC : F₁≤F₂ := by linarith [H.cut_gap,H.shift_small.1,H.shift_small.2]
  have hin (j : ℕ) (hj : j∈A) : src j∈L := by
    have hsrc := H.block_of_low j ((hA j hj).2.trans hC)
    exact Finset.mem_filter.mpr ⟨hsrc.1,hsrc.2 ▸ (hA j hj).2⟩
  have hOut (x : ℝ) (z : Fin d→ℝ) (hx : F₁≤x) : markedTest J a b lo hi t (unfolded N V x) z=0 :=
    zero_marked_above_all J a b lo hi t z (fun j hj=>
      (hCut j hj).trans_le (mul_le_mul_of_nonneg_left (hN hx) hV))
  have htot (j : ℕ) (hj : j∈A) :
      markedTest J a b lo hi t (unfolded N V (E j)) (Z j)=
        markedTest J a b lo hi t (unfolded N V (m (src j))) (boxMark (src j)) := by
    have hError := ordered_true_unfolded_error H hN hV hMod (hA j hj).2
    apply Finset.sum_congr rfl
    intro i hi'
    have hb := hBands _ (hL _ (hin j hj)).1 i hi'
    have hWin := window_inequality_same heps hb.1 hb.2 hError
    by_cases hx : unfolded N V (E j)∈Ioc (a i) (b i)
    · have hq : unfolded N V (m (src j))≤Q+eps := by
        have hf := (abs_le.mp hError).1
        linarith only [hf,hx.2,hQ i hi',heps]
      have hBox := spatial_box_match heps (hFaces _ (hL _ (hin j hj)).1 hq _ hi') (hMarks j (hA j hj).2)
      by_cases hZ : Z j∈spatialBox (lo i) (hi i)
      · rw [indicator_of_mem (Set.mem_prod.mpr ⟨hx,hZ⟩),indicator_of_mem (Set.mem_prod.mpr ⟨hWin.mp hx,hBox.mp hZ⟩)]
      · rw [indicator_of_notMem (fun h=>hZ h.2),indicator_of_notMem (fun h=>hZ (hBox.mpr h.2))]
    · rw [indicator_of_notMem (fun h=>hx h.1),indicator_of_notMem (fun h=>hx (hWin.mpr h.1))]
  calc
    _ = ∑ j∈A,markedTest J a b lo hi t (unfolded N V (E j)) (Z j) := by
      apply tsum_eq_sum
      intro j hj
      have hm : F₁≤E j := by
        by_contra h
        have hs := (H.lower j).trans (le_of_not_ge h)
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ordered_low_index_bound H hs),hs⟩)
      exact hOut _ _ hm
    _ = ∑ p∈L,markedTest J a b lo hi t (unfolded N V (m p)) (boxMark p) := by
      refine Finset.sum_bij (fun j _=>src j) hin ?_ ?_ htot
      · intro j hj k hk he
        by_contra hn
        exact H.distinct_blocks hn ((hA j hj).2.trans hC) ((hA k hk).2.trans hC) he
      · intro p hp
        obtain ⟨j,hj,hjp⟩ := H.all_low_blocks p (hL p hp).1 (hL p hp).2
        exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ordered_low_index_bound H hj),hj⟩,hjp⟩
    _ = _ := by
      apply Finset.sum_filter_of_ne
      intro p _ hn
      by_contra h
      exact hn (hOut _ _ (by linarith [H.shift_small.1,le_of_not_ge h]))

end LifshitzEnergy
