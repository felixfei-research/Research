import ZwartAnnular
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Set Filter
open scoped Topology
namespace ZwartFixed
noncomputable section

section Schedule
variable (r : ℕ→ℝ) (hr : Tendsto r atTop atTop)

include hr in
theorem exists_next (N : ℕ) (R : ℝ) : ∃ n : ℕ, N < n ∧ R<r n := by
  have he : ∀ᶠ n in atTop, R<r n := hr (eventually_gt_atTop R)
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  exact ⟨max (N+1) m, lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _),hm _ (le_max_right _ _)⟩

def nextN (N : ℕ) (R : ℝ) : ℕ := Classical.choose (exists_next r hr N R)

lemma next_spec (N : ℕ) (R : ℝ) : N<nextN r hr N R ∧ R<r (nextN r hr N R) :=
  Classical.choose_spec (exists_next r hr N R)

def preliminary : ℕ→ℕ×ℕ
  | 0 => (0,nextN r hr 0 1)
  | j+1 =>
    let k := (preliminary j).1
    let n := (preliminary j).2
    let K := max (k+1) (⌈((j:ℝ)+2)*r n⌉₊+1)
    (K,nextN r hr n (((j:ℝ)+2)*(K+1)))

def lowerCut (j : ℕ) := (preliminary r hr j).1
def subseq (j : ℕ) := (preliminary r hr j).2

lemma cutoff_lt_next (j : ℕ) : lowerCut r hr j < lowerCut r hr (j+1) := by
  unfold lowerCut
  rw [preliminary]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

lemma sub_lt_next (j : ℕ) : subseq r hr j < subseq r hr (j+1) := by
  unfold subseq
  rw [preliminary]
  exact (next_spec r hr _ _).1

lemma cutoff_lower (j : ℕ) : (j:ℝ)* (lowerCut r hr j : ℝ) < r (subseq r hr j) := by
  cases j with
  | zero => simpa [subseq,preliminary] using lt_trans (by norm_num : (0:ℝ)<1) (next_spec r hr 0 1).2
  | succ j =>
    have hh : ((j:ℝ)+2)*((lowerCut r hr (j+1):ℝ)+1) < r (subseq r hr (j+1)) := by
      unfold lowerCut subseq
      rw [preliminary]
      exact (next_spec r hr _ _).2
    push_cast
    nlinarith only [hh,show 0≤(j:ℝ) from Nat.cast_nonneg _,show 0≤(lowerCut r hr (j+1):ℝ) from Nat.cast_nonneg _]

lemma cut_upper (j : ℕ) : ((j:ℝ)+2)*r (subseq r hr j) < (lowerCut r hr (j+1):ℝ) := by
  unfold lowerCut subseq
  rw [preliminary]
  push_cast
  apply lt_of_lt_of_le
  · exact lt_of_le_of_lt (Nat.le_ceil _) (by linarith : (⌈((j:ℝ)+2)*r (preliminary r hr j).2⌉₊:ℝ) <
      (⌈((j:ℝ)+2)*r (preliminary r hr j).2⌉₊:ℝ)+1)
  · exact le_max_right _ _

lemma scale_positive (j : ℕ) : 0<r (subseq r hr j) :=
  (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_lt (cutoff_lower r hr j)

lemma in_band_eventually {a b : ℝ} (ha : 0<a) :
    ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, a≤(n:ℝ)/r (subseq r hr j) → (n:ℝ)/r (subseq r hr j)≤b →
      lowerCut r hr j≤n ∧ n<lowerCut r hr (j+1) := by
  have hcast : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ j : ℕ in atTop, 1/a < (j:ℝ) := hcast (eventually_gt_atTop (1/a))
  have h2 : ∀ᶠ j : ℕ in atTop, b < (j:ℝ) := hcast (eventually_gt_atTop b)
  filter_upwards [h1,h2] with j hj hj' n hn hn'
  have hrj := scale_positive r hr j
  have hmul : 1 < a*(j:ℝ) := by
    have h := (div_lt_iff₀ ha).mp hj
    linarith
  have hcut := cutoff_lower r hr j
  have hb := cut_upper r hr j
  have hlo : a*r (subseq r hr j) ≤ n := (le_div_iff₀ hrj).mp hn
  have hhi : (n:ℝ) ≤ b*r (subseq r hr j) := (div_le_iff₀ hrj).mp hn'
  have hconst : (lowerCut r hr j:ℝ) ≤ a*((j:ℝ)*(lowerCut r hr j:ℝ)) := by
    nlinarith only [mul_le_mul_of_nonneg_right hmul.le (show 0≤(lowerCut r hr j:ℝ) from Nat.cast_nonneg _)]
  have hLower : (lowerCut r hr j:ℝ)≤n := hconst.trans ((mul_le_mul_of_nonneg_left hcut.le ha.le).trans hlo)
  have hUpper : (n:ℝ) < (lowerCut r hr (j+1):ℝ) :=
    hhi.trans_lt ((mul_lt_mul_of_pos_right (show b<(j:ℝ)+2 by linarith) hrj).trans hb)
  exact ⟨by exact_mod_cast hLower,by exact_mod_cast hUpper⟩

lemma cutoff_le (j : ℕ) : j ≤ lowerCut r hr j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (cutoff_lt_next r hr j))

theorem exists_cut_index (n : ℕ) : ∃ j, n<lowerCut r hr (j+1) :=
  ⟨n, (Nat.lt_succ_self _).trans_le (cutoff_le r hr _)⟩

def annularIndex (n : ℕ) := Nat.find (exists_cut_index r hr n)

lemma annularIndex_eq {n j : ℕ} (hL : lowerCut r hr j≤n) (hU : n<lowerCut r hr (j+1)) :
    annularIndex r hr n=j := by
  apply le_antisymm (Nat.find_min' (exists_cut_index r hr n) (m:=j) hU)
  by_contra! hc
  have hs : annularIndex r hr n+1≤j := hc
  have hmono : Monotone (lowerCut r hr) := (strictMono_nat_of_lt_succ (cutoff_lt_next r hr)).monotone
  exact (not_lt_of_ge ((hmono hs).trans hL)) (Nat.find_spec (exists_cut_index r hr n))

def oneFixedPolicy := ZwartAnnular.mixed (lowerCut r hr) (annularIndex r hr)

lemma fixed_policy_in_band {a b : ℝ} (ha : 0<a) :
    ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, a≤(n:ℝ)/r (subseq r hr j) → (n:ℝ)/r (subseq r hr j)≤b →
      oneFixedPolicy r hr n = (j % 2 == 0) := by
  filter_upwards [in_band_eventually r hr (b:=b) ha] with j hj n hn hn'
  obtain ⟨hl,hu⟩ := hj n hn hn'
  simp [oneFixedPolicy,ZwartAnnular.mixed,annularIndex_eq r hr hl hu,hl,hu]
end Schedule
end
end ZwartFixed
