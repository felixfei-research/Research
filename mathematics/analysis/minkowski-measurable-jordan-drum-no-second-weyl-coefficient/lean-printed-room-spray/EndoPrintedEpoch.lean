import EndoBlocks
import EndoCells
import Mathlib.Analysis.SpecificLimits.Basic
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace EndoSpray

def epochBase (k : ℕ) : ℕ := 2^(2^k)
theorem epochBase_pos (k : ℕ) : 0 < epochBase k := by simp [epochBase]
theorem epochBase_inf : Tendsto epochBase atTop atTop :=
  (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp
    (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))

/-- The printed block J_{N_k}, with N_k=2^(2^k). -/
def paperEdge (p k : ℕ) : ℕ := blockEdge p (epochBase k)
def paperMid (p k : ℕ) : ℝ := Real.sqrt ((paperEdge p k : ℝ)*paperEdge p (k+1))

theorem epochBase_succ (k : ℕ) : epochBase (k+1) = (epochBase k)^2 := by
  unfold epochBase
  rw [show (2:ℕ)^(k+1)=2^k*2 from pow_succ 2 k, pow_mul]
theorem paperEdge_pos (p k : ℕ) : 0 < paperEdge p k :=
  (epochBase_pos k).trans_le (blockEdge_self_le p _)
theorem paperEdge_inf (p : ℕ) : Tendsto (paperEdge p) atTop atTop :=
  (blockEdge_inf p).comp epochBase_inf
theorem paperEdge_mono (p : ℕ) : Monotone (paperEdge p) :=
  (blockEdge_mono p).comp fun j k hjk =>
    pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) (pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) hjk)
theorem paperMid_pos (p k : ℕ) : 0 < paperMid p k :=
  Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (paperEdge_pos p k))
    (Nat.cast_pos.mpr (paperEdge_pos p (k+1))))

theorem paperMid_inf (p : ℕ) : Tendsto (paperMid p) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (paperEdge_inf p)
  refine tendsto_atTop_mono ?_ h
  intro k
  change (paperEdge p k : ℝ) ≤ paperMid p k
  unfold paperMid
  nth_rewrite 1 [← Real.sqrt_sq (Nat.cast_nonneg (paperEdge p k) : (0:ℝ) ≤ paperEdge p k)]
  apply Real.sqrt_le_sqrt
  rw [sq]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le (α:=ℝ)).mpr (paperEdge_mono p (Nat.le_succ k)))
    (Nat.cast_nonneg _ : (0:ℝ) ≤ paperEdge p k)

theorem paper_ratio_bound (p k : ℕ) :
    ((paperEdge p k : ℝ) / paperEdge p (k+1)) ≤ ((p+1:ℕ):ℝ)/(epochBase k : ℝ) := by
  let b := epochBase k
  have hb : 0 < b := epochBase_pos _
  have hE : (0:ℝ) < paperEdge p (k+1) := Nat.cast_pos.mpr (paperEdge_pos _ _)
  apply (div_le_div_iff₀ hE (Nat.cast_pos.mpr hb)).2
  have H₁ : paperEdge p k ≤ b^(p+1) := blockEdge_upper p b
  have H₂ := (div_le_iff₀ (by positivity : (0:ℝ)<((p+1:ℕ):ℝ))).mp
    (blockEdge_lower p (epochBase (k+1)))
  rw [epochBase_succ] at H₂
  have H₃ : b ≤ b^(p+1) := le_self_pow₀ hb (by omega)
  have HH := Nat.mul_le_mul H₁ H₃
  push_cast at H₂
  rw [← pow_mul, Nat.mul_comm 2 (p+1), pow_mul, sq] at H₂
  have HH' := (Nat.cast_le (α:=ℝ)).mpr HH
  push_cast at HH'
  exact HH'.trans (by simpa [paperEdge,epochBase_succ,b,mul_comm] using H₂)

theorem paper_ratio_zero (p : ℕ) :
    Tendsto (fun k => (paperEdge p k : ℝ) / paperEdge p (k+1)) atTop (𝓝 0) := by
  have H := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp epochBase_inf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (H.const_div_atTop ((p+1:ℕ):ℝ)) (fun _ => by positivity) (paper_ratio_bound p)

theorem paperMid_ratios (p k : ℕ) :
    (paperEdge p k : ℝ)/paperMid p k = Real.sqrt (paperEdge p k / (paperEdge p (k+1):ℝ)) ∧
    paperMid p k/(paperEdge p (k+1):ℝ) = Real.sqrt (paperEdge p k / (paperEdge p (k+1):ℝ)) := by
  have hx : (0:ℝ)<paperEdge p k := Nat.cast_pos.mpr (paperEdge_pos _ _)
  have hy : (0:ℝ)<paperEdge p (k+1) := Nat.cast_pos.mpr (paperEdge_pos _ _)
  rw [Real.sqrt_div hx.le,paperMid,Real.sqrt_mul hx.le]
  constructor
  · field_simp [(Real.sqrt_pos.mpr hx).ne',(Real.sqrt_pos.mpr hy).ne']
    nlinarith [Real.sq_sqrt hx.le]
  · field_simp [(Real.sqrt_pos.mpr hy).ne',hy.ne']
    nlinarith [Real.sq_sqrt hy.le]

theorem paperMid_lower_zero (p : ℕ) :
    Tendsto (fun k => (paperEdge p k : ℝ)/paperMid p k) atTop (𝓝 0) := by
  have H := Real.continuous_sqrt.continuousAt.tendsto.comp (paper_ratio_zero p)
  simpa [Function.comp_def, ← (paperMid_ratios p _).1] using H
theorem paperMid_upper_zero (p : ℕ) :
    Tendsto (fun k => paperMid p k/(paperEdge p (k+1):ℝ)) atTop (𝓝 0) := by
  refine (paperMid_lower_zero p).congr fun k => ?_
  rw [(paperMid_ratios p k).1,(paperMid_ratios p k).2]

def paperExists (p j : ℕ) : ∃ k, j+1 ≤ paperEdge p k :=
  (tendsto_atTop.mp (paperEdge_inf p) (j+1)).exists
def paperEpoch (p j : ℕ) : ℕ := Nat.find (paperExists p j)
def paperSignal (p j : ℕ) : Bool := decide (paperEpoch p j % 2 = 1)

theorem paperEpoch_eq {p j k : ℕ} (hl : paperEdge p k < j+1) (hr : j+1 ≤ paperEdge p (k+1)) :
    paperEpoch p j = k+1 := by
  let ex := paperExists p j
  change Nat.find ex = k+1
  refine le_antisymm (Nat.find_min' ex hr) ?_
  by_contra! h
  have hm : Nat.find ex ≤ k := by omega
  exact (not_le_of_gt hl) ((Nat.find_spec ex).trans (paperEdge_mono p hm))

theorem paper_epoch_event (p : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ k : ℕ in atTop, paperEpoch p (cellIndex (paperMid p k) t) = k+1 := by
  have hl := paperMid_lower_zero p (gt_mem_nhds ht)
  have hu := paperMid_upper_zero p (gt_mem_nhds (inv_pos.mpr ht))
  filter_upwards [hl,hu] with k hkL hkU
  have hU : (0:ℝ)<paperEdge p (k+1) := Nat.cast_pos.mpr (paperEdge_pos _ _)
  have he₁ : (paperEdge p k:ℝ)<paperMid p k*t := by
    simpa only [mul_comm] using (div_lt_iff₀ (paperMid_pos p k)).mp hkL
  have he₂ : paperMid p k * t ≤ (paperEdge p (k+1):ℝ) := by
    have H := (div_lt_iff₀ hU).mp hkU
    rw [inv_mul_eq_div] at H
    exact (lt_div_iff₀ ht).mp H |>.le
  have hc : 0 < ⌈paperMid p k*t⌉₊ :=
    Nat.lt_ceil.mpr (by simpa using mul_pos (paperMid_pos p k) ht)
  have hce : cellIndex (paperMid p k) t + 1 = ⌈paperMid p k*t⌉₊ := by unfold cellIndex; omega
  apply paperEpoch_eq
  · rw [hce]; exact Nat.lt_ceil.mpr he₁
  · rw [hce]; exact Nat.ceil_le.mpr he₂
#print axioms paper_epoch_event
