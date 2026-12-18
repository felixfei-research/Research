import SpanWindowGeometry
import Mathlib.Topology.Algebra.InfiniteSum.Order
open Set Finset Topology Filter
namespace SpanRanking

structure RankedLengths where
  value : ℕ→ℝ
  nonneg : ∀ n,0≤value n
  antitone : Antitone value
  summable : Summable value

noncomputable def truncatedMass (l : RankedLengths) (t : ℝ) : ℝ :=
  ∑' n,min (l.value n) t

noncomputable def count (l : RankedLengths) (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ n,l.value n≤t then Nat.find h else 0

theorem cutoff_exists (l : RankedLengths) {t : ℝ} (ht : 0<t) : ∃ n,l.value n≤t :=
  (l.summable.tendsto_atTop_zero.eventually_lt_const ht).exists.imp (fun _ h=>h.le)

theorem count_mem_iff (l : RankedLengths) {t : ℝ} (ht : 0<t) (n : ℕ) :
    n<count l t ↔ t<l.value n := by
  unfold count
  let h := cutoff_exists l ht
  rw [dif_pos h]
  constructor
  · intro hn
    exact lt_of_not_ge (Nat.find_min h hn)
  · intro hn
    by_contra hlt
    exact (not_lt_of_ge ((l.antitone (le_of_not_gt hlt)).trans (Nat.find_spec h))) hn

theorem count_card (l : RankedLengths) {t : ℝ} (ht : 0<t) :
    Set.ncard {n | t<l.value n}=count l t := by
  have he : {n | t<l.value n} = ↑(Finset.range (count l t)) := by
    ext n
    simp [count_mem_iff l ht]
  rw [he,Set.ncard_coe_finset,Finset.card_range]

theorem summable_truncated (l : RankedLengths) {t : ℝ} (ht : 0≤t) :
    Summable (fun n=>min (l.value n) t) :=
  Summable.of_nonneg_of_le (fun n=>le_min (l.nonneg n) ht) (fun _=>min_le_left _ _) l.summable

theorem finite_count_prod (l : RankedLengths) {t : ℝ} (ht : 0<t) (c : ℝ) :
    (∑' n : ℕ,if t<l.value n then c else 0) = c*(count l t:ℝ) := by
  classical
  rw [tsum_eq_sum (s:=Finset.range (count l t))]
  · simp only [←count_mem_iff l ht]
    calc
      _ = ∑ _ ∈ Finset.range (count l t),c :=
        sum_congr rfl (fun n hn=>if_pos (Finset.mem_range.mp hn))
      _ = _ := by simp [mul_comm]
  · intro n hn
    apply if_neg
    simpa only [Finset.mem_range,count_mem_iff l ht] using hn

theorem finite_count_prod_summable (l : RankedLengths) {t : ℝ} (ht : 0<t) (c : ℝ) :
    Summable (fun n : ℕ=>if t<l.value n then c else 0) :=
  summable_of_ne_finset_zero (s:=Finset.range (count l t)) (fun n hn =>
    if_neg (by simpa only [Finset.mem_range,count_mem_iff l ht] using hn))

theorem truncated_count_bounds (l : RankedLengths) {t s : ℝ} (ht : 0<t)
    (hs : 0<s) (hst : s<t) :
    truncatedMass l (t+s)-truncatedMass l t ≤ s*(count l t:ℝ) ∧
      s*(count l t:ℝ)≤truncatedMass l t-truncatedMass l (t-s) := by
  have hplus n : min (l.value n) (t+s)-min (l.value n) t ≤ if t<l.value n then s else 0 := by
    by_cases h : t<l.value n
    · rw [if_pos h,min_eq_right h.le]
      linarith [min_le_right (l.value n) (t+s)]
    · have hh : l.value n≤t := le_of_not_gt h
      rw [if_neg h,min_eq_left hh,min_eq_left (by linarith),sub_self]
  have hminus n : (if t<l.value n then s else 0) ≤ min (l.value n) t-min (l.value n) (t-s) := by
    by_cases h : t<l.value n
    · rw [if_pos h,min_eq_right h.le,min_eq_right (by linarith)]
      ring_nf
      exact le_rfl
    · rw [if_neg h]
      exact sub_nonneg.mpr (min_le_min le_rfl (by linarith))
  have hS1 := summable_truncated l (by linarith : 0≤t+s)
  have hS2 := summable_truncated l ht.le
  have hS3 := summable_truncated l (by linarith : 0≤t-s)
  have hCount:=finite_count_prod_summable l ht s
  have h1 := tsum_le_tsum hplus (hS1.sub hS2) hCount
  have h2 := tsum_le_tsum hminus hCount (hS2.sub hS3)
  rw [finite_count_prod l ht s,hS1.tsum_sub hS2] at h1
  rw [finite_count_prod l ht s,hS2.tsum_sub hS3] at h2
  exact ⟨h1,h2⟩

end SpanRanking

namespace SpanRanking
open MeasureTheory
open scoped ENNReal

theorem curve_is_window_measure (l : RankedLengths) {a b : ℕ→ℝ}
    (hLen : ∀ i,l.value i=b i-a i) (hab : ∀ i,a i<b i) (hb : ∀ i,b i≤1)
    (hd : Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    {e : ℝ} (he : 0≤e) :
    ENNReal.ofReal (truncatedMass l e)=volume (forwardCross (intervalUnion a b) e) := by
  rw [actual_window_length_curve hab hb hd he, truncatedMass,
    ENNReal.ofReal_tsum_of_nonneg (fun n=>le_min (l.nonneg n) he) (summable_truncated l he)]
  simp_rw [hLen]

end SpanRanking
