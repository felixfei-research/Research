import EndoLimit
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace EndoSpray

def blockEdge (p n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (i+1)^p

theorem blockEdge_succ (p n : ℕ) : blockEdge p (n+1) = blockEdge p n+(n+1)^p := by
  simp [blockEdge,Finset.sum_range_succ]

theorem blockEdge_self_le (p n : ℕ) : n ≤ blockEdge p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [blockEdge_succ]
    have H : 1 ≤ (n+1)^p := one_le_pow₀ (Nat.succ_le_succ (Nat.zero_le _))
    omega

theorem blockEdge_inf (p : ℕ) : Tendsto (blockEdge p) atTop atTop :=
  tendsto_atTop_mono (blockEdge_self_le p) tendsto_id

theorem blockEdge_mono (p : ℕ) : Monotone (blockEdge p) :=
  monotone_nat_of_le_succ (fun n => by rw [blockEdge_succ]; omega)

theorem blockEdge_lower (p n : ℕ) : (n:ℝ)^(p+1)/(p+1 : ℕ) ≤ blockEdge p n := by
  have hm : MonotoneOn (fun x : ℝ => x^p) (Icc (0:ℝ) (0+n)) :=
    fun x hx y hy h => pow_le_pow_left₀ hx.1 h _
  have H := hm.integral_le_sum
  simp only [zero_add, integral_pow,zero_pow (by omega : p+1 ≠ 0), sub_zero,
    Nat.cast_add,Nat.cast_one] at H
  simpa [blockEdge] using H

theorem blockEdge_upper (p n : ℕ) : blockEdge p n ≤ n^(p+1) := by
  unfold blockEdge
  rw [pow_succ,mul_comm]
  calc
    _ ≤ ∑ _i ∈ Finset.range n, n^p := Finset.sum_le_sum fun i hi =>
      pow_le_pow_left' (Nat.succ_le_of_lt (Finset.mem_range.mp hi)) _
    _ = n*n^p := by simp

def blockExists (p j : ℕ) : ∃ n, j+1 ≤ blockEdge p n :=
  ⟨j+1,blockEdge_self_le p _⟩
def blockIndex (p j : ℕ) : ℕ := Nat.find (blockExists p j)
def blockTop (p j : ℕ) : ℕ := blockEdge p (blockIndex p j)

theorem blockIndex_pos (p j : ℕ) : 0 < blockIndex p j := by
  have he := Nat.find_spec (blockExists p j)
  by_contra! h
  have hh : blockIndex p j = 0 := by omega
  change j+1 ≤ blockEdge p (blockIndex p j) at he
  simp [hh,blockEdge] at he

theorem blockTop_ge (p j : ℕ) : j+1 ≤ blockTop p j := Nat.find_spec (blockExists p j)

theorem blockPrev_lt (p j : ℕ) : blockEdge p (blockIndex p j - 1) < j+1 := by
  have hb : blockIndex p j-1 < blockIndex p j := by have h := blockIndex_pos p j; omega
  exact lt_of_not_ge (Nat.find_min (blockExists p j) (show _ < Nat.find (blockExists p j) from hb))

theorem blockIndex_inf (p : ℕ) : Tendsto (blockIndex p) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  refine eventually_atTop.mpr ⟨blockEdge p n, fun j hj => ?_⟩
  by_contra! h
  have H := blockEdge_mono p h.le
  have H' := blockTop_ge p j
  unfold blockTop at H'
  omega

theorem block_last_gap (p j : ℕ) : blockTop p j - (j+1) ≤ (blockIndex p j)^p := by
  have hpos := blockIndex_pos p j
  have hprev := blockPrev_lt p j
  have h := blockEdge_succ p (blockIndex p j - 1)
  rw [show blockIndex p j-1+1=blockIndex p j by omega] at h
  unfold blockTop
  omega

theorem block_ratio (p : ℕ) :
    Tendsto (fun j => ((j+1:ℕ):ℝ)/(blockTop p j : ℝ)) atTop (𝓝 1) := by
  have Ht : Tendsto (fun j => (blockIndex p j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (blockIndex_inf p)
  have ht := Ht.const_div_atTop ((p+1:ℕ):ℝ)
  have hh : Tendsto (fun j => 1-((p+1:ℕ):ℝ)/(blockIndex p j : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds ?_ ?_
  · intro j
    let n := blockIndex p j
    let E := (blockTop p j : ℝ)
    have hn : (0:ℝ)<n := by exact_mod_cast blockIndex_pos p j
    have hE : 0 < E := by
      unfold E; exact_mod_cast (show 0 < blockTop p j from (Nat.succ_pos j).trans_le (blockTop_ge p j))
    have h0 : E - (j+1) ≤ (n:ℝ)^p := by
      have M := (Nat.sub_le_iff_le_add).mp (block_last_gap p j)
      have Mr := (Nat.cast_le (α:=ℝ)).mpr M
      push_cast at Mr
      change E ≤ (n:ℝ)^p+(j+1) at Mr
      linarith
    have hL : (n:ℝ)^p*(n:ℝ) ≤ E*((p+1:ℕ):ℝ) := by
      have H := (div_le_iff₀ (by positivity : (0:ℝ)<((p+1:ℕ):ℝ))).mp (blockEdge_lower p n)
      simpa [pow_succ,n,E,blockTop] using H
    have Hb : (n:ℝ)^p/E ≤ ((p+1:ℕ):ℝ)/n :=
      (div_le_div_iff₀ hE hn).2 (by simpa only [mul_comm] using hL)
    have hC := (div_le_div_iff_of_pos_right hE).2 h0
    rw [sub_div,div_self hE.ne'] at hC
    change 1 - ((p+1:ℕ):ℝ)/(n:ℝ) ≤ ((j+1:ℕ):ℝ)/E
    simp only [Nat.cast_succ] at hC Hb ⊢
    linarith only [hC,Hb]
  · intro j
    have hj : 0 < blockTop p j := (Nat.succ_pos j).trans_le (blockTop_ge p j)
    have hj' : (0:ℝ)<blockTop p j := Nat.cast_pos.mpr hj
    exact (div_le_one hj').mpr (Nat.cast_le.mpr (blockTop_ge p j))

#print axioms block_ratio
