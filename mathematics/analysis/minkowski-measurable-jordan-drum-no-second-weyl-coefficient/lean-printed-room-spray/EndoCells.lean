import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor
open Set Filter MeasureTheory Function
open scoped Topology
noncomputable section
namespace EndoSpray

def cell (J : ℝ) (n : ℕ) : Set ℝ := Ioc ((n:ℝ)/J) ((n+1:ℝ)/J)
def cellIndex (J t : ℝ) : ℕ := ⌈J*t⌉₊-1
def cellStep (J : ℝ) (a : ℕ → ℝ) (t : ℝ) : ℝ := a (cellIndex J t)

theorem cell_index {J t : ℝ} (hJ : 0 < J) (n : ℕ) (ht : t ∈ cell J n) :
    cellIndex J t = n := by
  have hi : (n:ℝ)<J*t := by
    have h := (div_lt_iff₀ hJ).mp ht.1
    simpa [mul_comm] using h
  have h₀ : J*t ≤ ((n+1:ℕ):ℝ) := by
    have h := (le_div_iff₀ hJ).mp ht.2
    simpa [Nat.cast_succ,mul_comm] using h
  have hn : ⌈J*t⌉₊ ≤ n+1 := Nat.ceil_le.mpr h₀
  have hlt : n < ⌈J*t⌉₊ := Nat.lt_ceil.mpr hi
  unfold cellIndex
  omega

theorem mem_own_cell {J t : ℝ} (hJ : 0 < J) (ht : 0 < t) :
    t ∈ cell J (cellIndex J t) := by
  have hpos : 0 < J*t := mul_pos hJ ht
  have hceil : 0 < ⌈J*t⌉₊ := Nat.lt_ceil.mpr (by simpa using hpos)
  have he : cellIndex J t + 1 = ⌈J*t⌉₊ := by unfold cellIndex; omega
  have hprev : (cellIndex J t : ℝ)+1 = ⌈J*t⌉₊ := by exact_mod_cast he
  constructor
  · apply (div_lt_iff₀ hJ).2
    have hh := Nat.ceil_lt_add_one hpos.le
    linarith only [hprev,hh,mul_comm J t]
  · apply (le_div_iff₀ hJ).2
    rw [hprev,mul_comm t J]
    exact Nat.le_ceil _

theorem union_cell {J : ℝ} (hJ : 0 < J) : (⋃ n, cell J n) = Ioi 0 := by
  ext t
  constructor
  · intro ht
    obtain ⟨n,hn⟩ := mem_iUnion.mp ht
    exact (div_nonneg (Nat.cast_nonneg n) hJ.le).trans_lt hn.1
  · intro ht
    exact mem_iUnion.mpr ⟨cellIndex J t,mem_own_cell hJ ht⟩

theorem pairwise_cell {J : ℝ} (hJ : 0 < J) : Pairwise (Disjoint on cell J) := by
  intro n m hnm
  apply disjoint_left.mpr
  intro t hn hm
  exact hnm ((cell_index hJ n hn).symm.trans (cell_index hJ m hm))

theorem integral_step {J : ℝ} (hJ : 0 < J) (a : ℕ → ℝ)
    (ha : IntegrableOn (cellStep J a) (Ioi 0)) :
    (∫ t in Ioi 0, cellStep J a t) = (∑' n, a n)/J := by
  have ha' : IntegrableOn (cellStep J a) (⋃ n, cell J n) := by rwa [union_cell hJ]
  rw [← union_cell hJ,integral_iUnion (s:=cell J) (fun _ => measurableSet_Ioc) (pairwise_cell hJ) ha']
  have H (n : ℕ) : (∫ t in cell J n, cellStep J a t) = a n / J := by
    rw [setIntegral_congr_fun (s:=cell J n) measurableSet_Ioc (g:=fun _ => a n)
      (by intro t ht; simp [cellStep,cell_index hJ n ht])]
    rw [setIntegral_const, measureReal_def,cell,Real.volume_Ioc]
    have hh : 0 ≤ ((n:ℝ)+1)/J-(n:ℝ)/J := by rw [← sub_div, add_sub_cancel_left]; positivity
    rw [ENNReal.toReal_ofReal hh,smul_eq_mul]
    ring
  simp_rw [H,div_eq_mul_inv,tsum_mul_right]

#print axioms integral_step
