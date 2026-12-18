import EndoPrintedScale
import Mathlib.Analysis.PSeries
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace EndoSpray

def pairCount (m : Bool) (v : ℝ) : ℝ :=
  if m then count 1 v+count (3/2) v else 2*count (5/4) v

theorem pair_eq_count (m : Bool) (v : ℝ) :
    pair m v = pairCount m v - (5/2)*v/(4*Real.pi) := by
  cases m <;> simp [pair,pairCount,pairA,pairB,remainder] <;> ring

def paperCount (D : ℝ) (p : ℕ) (m : ℕ → Bool) (energy : ℝ) : ℝ :=
  ∑' n, pairCount (m n) (energy * (paperScale D p n)^2)

def paperArea (D : ℝ) (p : ℕ) : ℝ := (5/2)*(∑' n, (paperScale D p n)^2)

theorem summable_paperScale_sq {D : ℝ} (hD₁ : 1 < D) (hD₂ : D < 2) (p : ℕ) :
    Summable (fun n => paperScale D p n ^ 2) := by
  have hD : 0 < D := by linarith
  have h : -2/D < -1 := (div_lt_iff₀ hD).2 (by linarith)
  have H : Summable fun n : ℕ => ((n:ℝ)+1)^(-2/D) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr h)
  refine H.of_nonneg_of_le (fun n => sq_nonneg _) ?_
  intro n
  rw [paperScale_sq]
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hE : ((n:ℝ)+1) ≤ (blockTop p n : ℝ) := by exact_mod_cast blockTop_ge p n
  exact (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (div_neg_of_neg_of_pos (by norm_num) hD)).antitoneOn
    hn (hn.trans_le hE) hE


theorem sum_paperPairCount {D energy : ℝ} (hD₁ : 1 < D) (hD₂ : D < 2) (p : ℕ) (m : ℕ → Bool) :
    Summable (fun n => pairCount (m n) (energy*(paperScale D p n)^2)) := by
  have HT : Tendsto (fun n : ℕ => energy*paperScale D p n^2) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using (summable_paperScale_sq hD₁ hD₂ p).tendsto_atTop_zero.const_mul energy
  have HE : ∀ᶠ n in atTop, energy*paperScale D p n^2 < 1 := HT (gt_mem_nhds zero_lt_one)
  obtain ⟨N,hN⟩ := eventually_atTop.mp HE
  apply summable_of_ne_finset_zero (s:=Finset.range N)
  intro n hn
  have hsmall := (hN n (Nat.le_of_not_lt (fun h => hn (Finset.mem_range.mpr h)))).le
  simp [pairCount,count_zero_small (by norm_num : (0:ℝ)<1) hsmall,
    count_zero_small (by norm_num : (0:ℝ)<3/2) hsmall,
    count_zero_small (by norm_num : (0:ℝ)<5/4) hsmall]

theorem sum_paperRemainder {D energy : ℝ} (hD₁ : 1 < D) (hD₂ : D < 2) (p : ℕ) (m : ℕ → Bool) :
    (∑' n, pair (m n) (energy*(paperScale D p n)^2)) =
      paperCount D p m energy - paperArea D p * energy/(4*Real.pi) := by
  have h₁ := sum_paperPairCount (energy:=energy) hD₁ hD₂ p m
  have h₂ := (summable_paperScale_sq hD₁ hD₂ p).mul_left (5/(2:ℝ)*energy/(4*Real.pi))
  simp_rw [pair_eq_count,show ∀ n : ℕ, (5/2:ℝ)*(energy*paperScale D p n^2)/(4*Real.pi) =
      (5/2*energy/(4*Real.pi))*paperScale D p n^2 from fun n => by ring]
  rw [h₁.tsum_sub h₂,tsum_mul_left,paperCount,paperArea]
  ring

#print axioms sum_paperRemainder
