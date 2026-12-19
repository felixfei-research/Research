import LifshitzOrderedEnergy
import LifshitzBlockCounts
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators
namespace LifshitzEnergy

/-- Both boundary strips use half-open intervals, so the absence
condition also handles equality at the original cut. -/
def avoidsBoundary (eps cut x : ℝ) : Prop := x∉Ioc (cut-eps) (cut+eps)

lemma low_inequality_same {eps δ cut x z : ℝ} (hd : δ<eps) (hx : avoidsBoundary eps cut x)
    (he : |z-x|≤δ) : z≤cut↔x≤cut := by
  have h := abs_le.mp he
  constructor
  · intro hz
    by_contra hn
    exact hx ⟨by linarith,by linarith⟩
  · intro hz
    by_contra hn
    exact hx ⟨by linarith,by linarith⟩

lemma window_inequality_same {eps δ a b x z : ℝ} (hd : δ<eps)
    (ha : avoidsBoundary eps a x) (hb : avoidsBoundary eps b x) (he : |z-x|≤δ) :
    z∈Ioc a b↔x∈Ioc a b := by
  simp only [mem_Ioc,←not_le]
  rw [low_inequality_same hd ha he,low_inequality_same hd hb he]

lemma zero_interval_above_all {κ : Type*} (J : Finset κ) (a b t : κ→ℝ) {x : ℝ}
    (h : ∀ j∈J,b j<x) : intervalTest J a b t x=0 :=
  Finset.sum_eq_zero fun j hj=>indicator_of_notMem (fun hx=>not_lt_of_ge hx.2 (h j hj)) _

theorem actual_ordered_window_tests {ι κ : Type*}
    {B : Finset ι} {m : ι→ℝ} {shifted E : ℕ→ℝ} {F₁ F₂ η σ : ℝ} {src : ℕ→ι}
    (H : GoodOrderedSpectrum B m shifted E F₁ F₂ η σ src)
    {N : ℝ→ℝ} (hN : Monotone N) {V δ eps : ℝ} (hV : 0≤V) (heps : δ<eps)
    (hMod : ∀ e≤F₁,V*(N (e+2*σ)-N (e-2*σ))≤δ)
    (J : Finset κ) (a b t : κ→ℝ)
    (hCut : ∀ j∈J,b j<unfolded N V F₁)
    (hBands : ∀ p∈B,∀ j∈J,avoidsBoundary eps (a j) (unfolded N V (m p)) ∧
      avoidsBoundary eps (b j) (unfolded N V (m p))) :
    (∑ j∈Finset.range B.card,intervalTest J a b t (unfolded N V (E j)))=
      ∑ p∈B,intervalTest J a b t (unfolded N V (m p)) := by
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
  have htot (j : ℕ) (hj : j∈A) :
      intervalTest J a b t (unfolded N V (E j))=
        intervalTest J a b t (unfolded N V (m (src j))) := by
    have hError := ordered_true_unfolded_error H hN hV hMod (hA j hj).2
    apply Finset.sum_congr rfl
    intro i hi
    have hb := hBands _ (hL _ (hin j hj)).1 i hi
    have he := window_inequality_same heps hb.1 hb.2 hError
    by_cases hx : unfolded N V (E j)∈Ioc (a i) (b i)
    · rw [indicator_of_mem hx,indicator_of_mem (he.mp hx)]
    · rw [indicator_of_notMem hx,indicator_of_notMem (fun hr=>hx (he.mpr hr))]
  have hOut (x : ℝ) (hx : F₁≤x) : intervalTest J a b t (unfolded N V x)=0 :=
    zero_interval_above_all _ _ _ _ (fun j hj=>
      (hCut j hj).trans_le (mul_le_mul_of_nonneg_left (hN hx) hV))
  calc
    _ = ∑ j∈A,intervalTest J a b t (unfolded N V (E j)) := by
      symm
      apply Finset.sum_filter_of_ne
      intro j _ hn
      by_contra h
      exact hn (hOut _ ((le_of_not_ge h).trans (H.lower j)))
    _ = ∑ p∈L,intervalTest J a b t (unfolded N V (m p)) := by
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
      exact hn (hOut _ (by linarith [H.shift_small.1,le_of_not_ge h]))

lemma actual_low_points_finite_and_simple {ι : Type*}
    {B : Finset ι} {m : ι→ℝ} {shifted E : ℕ→ℝ} {F₁ F₂ η σ : ℝ} {src : ℕ→ι}
    (H : GoodOrderedSpectrum B m shifted E F₁ F₂ η σ src)
    {N : ℝ→ℝ} (hN : Monotone N) {V y : ℝ} (hV : 0≤V) (hy : y<unfolded N V F₁)
    {j : ℕ} (hj : unfolded N V (E j)≤y) : j<B.card ∧ ∀ i, E i=E j→i=j := by
  have hE : E j≤F₁ := by
    by_contra hn
    have h := mul_le_mul_of_nonneg_left (hN (le_of_not_ge hn)) hV
    exact (not_lt_of_ge (h.trans hj)) hy
  have hlow := (H.lower j).trans hE
  refine ⟨ordered_low_index_bound H hlow,?_⟩
  intro i he
  rcases lt_trichotomy i j with hij|rfl|hji
  · have hi : shifted i≤F₁ := (H.lower i).trans (by simpa [he] using hE)
    exact False.elim (not_lt_of_ge he.ge
      ((actual_minmax_ordered_match H hi).2.2.2.trans_le (H.energy_mono (by omega))))
  · rfl
  · exact False.elim (not_lt_of_ge he.le
      ((actual_minmax_ordered_match H hlow).2.2.2.trans_le (H.energy_mono (by omega))))

end LifshitzEnergy
