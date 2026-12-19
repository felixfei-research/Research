import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open Set Filter Topology MeasureTheory
open scoped Topology ENNReal BigOperators
namespace LifshitzEnergy

/-- The physical IDS inverse (not a randomized generalized inverse). -/
noncomputable def physicalQuantile (N : ℝ→ℝ) (V y : ℝ) : ℝ :=
  sInf {E | y/V≤N E}

def unfolded (N : ℝ→ℝ) (V E : ℝ) : ℝ := V*N E

lemma quantile_below_level {N : ℝ→ℝ} {V y E : ℝ}
    (hb : BddBelow {x | y/V≤N x}) (hE : y/V≤N E) :
    physicalQuantile N V y≤E := csInf_le hb hE

lemma unfolded_bracket {N : ℝ→ℝ} (hN : Monotone N) {V y lo hi E : ℝ} (hV : 0≤V)
    (hlo : unfolded N V lo≤y) (hhi : y<unfolded N V hi) :
    (E≤lo→unfolded N V E≤y) ∧ (unfolded N V E≤y→E≤hi) := by
  constructor
  · exact fun h=>(mul_le_mul_of_nonneg_left (hN h) hV).trans hlo
  · intro h
    by_contra hn
    exact (not_lt_of_ge (h.trans' (mul_le_mul_of_nonneg_left (hN (le_of_not_ge hn)) hV))) hhi

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def blockCutProb (μ : Measure Ω) (m : Ω→ℝ) (E : ℝ) :=
  μ.real {ω | m ω≤E}

noncomputable def blockUnfoldProb (μ : Measure Ω) (N : ℝ→ℝ) (V y : ℝ) (m : Ω→ℝ) :=
  μ.real {ω | unfolded N V (m ω)≤y}

lemma block_prob_bracket (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℝ→ℝ}
    (hN : Monotone N) {V y lo hi : ℝ} (hV : 0≤V) (m : Ω→ℝ)
    (hlo : unfolded N V lo≤y) (hhi : y<unfolded N V hi) :
    blockCutProb μ m lo≤blockUnfoldProb μ N V y m ∧
      blockUnfoldProb μ N V y m≤blockCutProb μ m hi := by
  exact ⟨measureReal_mono (fun ω h=>(unfolded_bracket hN hV hlo hhi).1 h),
    measureReal_mono (fun ω h=>(unfolded_bracket hN hV hlo hhi).2 h)⟩

/-- Equations (3) and (18) at physical cutoffs, for the actual block minima.
The target in the conclusion is the unmodified IDS of those minima. -/
theorem physical_block_intensity {ι : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ→Finset ι) (m : ℕ→ι→Ω→ℝ) (N : ℝ→ℝ) (hN : Monotone N)
    (V : ℕ→ℝ) (hV : ∀ n,0≤V n) (a : ℝ) (ha : 0≤a)
    (hQ : ∀ y>0,Tendsto (fun n=>unfolded N (V n) (physicalQuantile N (V n) y)) atTop (𝓝 y))
    (hB : ∀ y>0,Tendsto (fun n=>∑ i∈B n,blockCutProb μ (m n i) (physicalQuantile N (V n) y))
      atTop (𝓝 (y*a)))
    {y : ℝ} (hy : 0<y) :
    Tendsto (fun n=>∑ i∈B n,blockUnfoldProb μ N (V n) y (m n i)) atTop (𝓝 (y*a)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    let d := min (y/2) ((y*a-l)/(2*(a+1)))
    have hd : 0<d := lt_min (by positivity) (div_pos (sub_pos.mpr hl) (by positivity))
    have hdy : 0<y-d := by have h : d≤y/2 := min_le_left _ _; linarith
    have hda : d*a≤(y*a-l)/2 := by
      have hn : 0<2*(a+1) := by positivity
      have hh := (le_div_iff₀ hn).mp (min_le_right (y/2) ((y*a-l)/(2*(a+1))))
      nlinarith only [hh,hd.le]
    have hLa : l<(y-d)*a := by nlinarith only [hda,hl]
    filter_upwards [(hQ _ hdy).eventually (gt_mem_nhds (by linarith : y-d<y)),
      (hB _ hdy).eventually (lt_mem_nhds hLa)] with n hq hsum
    refine hsum.trans_le (Finset.sum_le_sum (fun i _=>?_))
    exact measureReal_mono (fun ω h=>(mul_le_mul_of_nonneg_left (hN h) (hV n)).trans hq.le)
  · intro u hu
    let d := (u-y*a)/(2*(a+1))
    have hd : 0<d := div_pos (sub_pos.mpr hu) (by positivity)
    have hdy : 0<y+d := by positivity
    have hda : d*a≤(u-y*a)/2 := by
      have he : d*(2*(a+1))=u-y*a := by dsimp [d]; field_simp
      nlinarith only [he,hd.le]
    have hUa : (y+d)*a<u := by nlinarith only [hda,hu]
    filter_upwards [(hQ _ hdy).eventually (lt_mem_nhds (by linarith : y<y+d)),
      (hB _ hdy).eventually (gt_mem_nhds hUa)] with n hq hsum
    refine lt_of_le_of_lt (Finset.sum_le_sum (fun i _=>?_)) hsum
    exact measureReal_mono (fun ω h=>by
      by_contra hn
      exact (not_lt_of_ge (h.trans' (mul_le_mul_of_nonneg_left (hN (le_of_not_ge hn)) (hV n)))) hq)

end LifshitzEnergy
