import EndoBlocks
import EndoCells
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace EndoSpray

def paperScale (D : ℝ) (p n : ℕ) : ℝ := (blockTop p n : ℝ)^(-1/D)
def paperEnergyAt (D : ℝ) (p : ℕ) (J t : ℝ) : ℝ :=
  ((blockTop p (cellIndex J t) : ℝ)/J)^(-2/D)

theorem cellIndex_inf {t : ℝ} (ht : 0 < t) :
    Tendsto (fun J : ℝ => cellIndex J t) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (((n:ℝ)+1)/t)] with J hJ
  have h := (div_le_iff₀ ht).mp hJ
  have H : ((n+1:ℕ):ℝ) ≤ (⌈J*t⌉₊:ℝ) := by push_cast; exact h.trans (Nat.le_ceil _)
  have HH := Nat.cast_le.mp H
  unfold cellIndex
  omega

theorem paperEnergy_meas (D : ℝ) (p : ℕ) (J : ℝ) : Measurable (paperEnergyAt D p J) := by
  have hj : Measurable (cellIndex J) :=
    (measurable_of_countable (fun n : ℕ => n-1)).comp
      (Nat.measurable_ceil.comp (show Measurable (fun t : ℝ => J*t) from measurable_const.mul measurable_id))
  exact (((measurable_of_countable (fun n : ℕ => (blockTop p n : ℝ))).comp hj).div_const _).pow_const _

theorem paperEnergy_le {D J t : ℝ} {p : ℕ} (hD : 0 < D) (hJ : 0 < J) (ht : 0 < t) :
    0 ≤ paperEnergyAt D p J t ∧ paperEnergyAt D p J t ≤ t^(-2/D) := by
  have hceil : 0 < ⌈J*t⌉₊ := Nat.lt_ceil.mpr (by simpa using mul_pos hJ ht)
  have hij : cellIndex J t+1=⌈J*t⌉₊ := by unfold cellIndex; omega
  have h : J*t ≤ (blockTop p (cellIndex J t):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (hij ▸ blockTop_ge p (cellIndex J t)))
  have hx : t ≤ (blockTop p (cellIndex J t):ℝ)/J := (le_div_iff₀ hJ).mpr (by simpa [mul_comm] using h)
  exact ⟨Real.rpow_nonneg (ht.le.trans hx) _,
    (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (div_neg_of_neg_of_pos (by norm_num) hD)).antitoneOn
      ht (ht.trans_le hx) hx⟩

theorem paperEnergy_limit {D t : ℝ} (p : ℕ) (ht : 0 < t) :
    Tendsto (fun J => paperEnergyAt D p J t) atTop (𝓝 (t^(-2/D))) := by
  have hr := (block_ratio p).comp (cellIndex_inf ht)
  have hceil : Tendsto (fun J : ℝ => ((⌈J*t⌉₊:ℝ)/J)) atTop (𝓝 t) := by
    simpa only [mul_comm] using (tendsto_nat_ceil_mul_div_atTop ht.le)
  have H := hceil.div hr (by norm_num : (1:ℝ)≠0)
  have HH : Tendsto (fun J : ℝ => (blockTop p (cellIndex J t):ℝ)/J) atTop (𝓝 t) := by
    rw [div_one] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with J hJ
    have hp : 0 < ⌈J*t⌉₊ := Nat.lt_ceil.mpr (by simpa using mul_pos hJ ht)
    have he : cellIndex J t+1=⌈J*t⌉₊ := by unfold cellIndex; omega
    change ((⌈J*t⌉₊ : ℝ)/J) / (((cellIndex J t+1:ℕ):ℝ)/(blockTop p (cellIndex J t):ℝ)) = _
    rw [he]
    have hn : (⌈J*t⌉₊ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
    field_simp [hJ.ne', hn]
  exact (Real.continuousAt_rpow_const t (-2/D) (Or.inl ht.ne')).tendsto.comp HH

theorem paperScale_sq (D : ℝ) (p j : ℕ) :
    paperScale D p j ^ 2 = (blockTop p j : ℝ)^(-2/D) := by
  unfold paperScale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) _ 2]
  congr 1
  push_cast
  ring

theorem paperEnergy_is_scaled {D J : ℝ} (p : ℕ) (hJ : 0 < J) (t : ℝ) :
    paperEnergyAt D p J t = J^(2/D)*paperScale D p (cellIndex J t)^2 := by
  unfold paperEnergyAt
  rw [paperScale_sq,Real.div_rpow (Nat.cast_nonneg _) hJ.le,
    show -2/D = -(2/D) by ring, Real.rpow_neg hJ.le,div_inv_eq_mul,mul_comm]

#print axioms paperEnergy_limit
