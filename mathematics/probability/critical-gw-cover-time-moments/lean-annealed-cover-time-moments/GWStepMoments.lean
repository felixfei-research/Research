import GWStepDistribution

open scoped BigOperators ENNReal NNReal
open Finset SimpleGraph GWFringe MeasureTheory Set
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

def normalizedWorstMean {n : ℕ} (x : Word n) : ℝ :=
  (worstCoverMean x).toReal / normalizedStepScale n

def wordStepMoment {n : ℕ} (x : Word n) (ret : Bool) (q : ℕ) : ℝ≥0∞ :=
  ∑' t : ℕ, wordCompleteMass x ret t *
    ENNReal.ofReal (((t:ℝ)/normalizedStepScale n)^q)

set_option maxHeartbeats 850000 in
theorem word_step_moment_le {n : ℕ} (x : Word n) (ret : Bool) (q : ℕ) (hq : 0<q)
    (hF : worstCoverMean x<⊤) :
    wordStepMoment x ret q≤ENNReal.ofReal (momentConstant q*((8*normalizedWorstMean x+4)^q)) := by
  have hC : 0≤momentConstant q := tsum_nonneg fun _=>by positivity
  have hS : 0<normalizedStepScale n := zero_lt_one.trans_le (normalizedStepScale_one_le n)
  unfold wordStepMoment
  by_cases h : GoodWord x ∧ n≠0
  · let M := (worstCoverMean x).toReal
    let k := ⌈4*M⌉₊+1
    have hM : 0≤M := ENNReal.toReal_nonneg
    have hk : 0<k := by dsimp [k]; omega
    have hsize : 4*M≤(k:ℝ) := by
      have he := Nat.le_ceil (4*M)
      dsimp [k]; push_cast; linarith
    have hks : (k:ℝ)≤4*M+2 := by
      have he := Nat.ceil_lt_add_one (show 0≤4*M by positivity)
      dsimp [k]; push_cast; linarith
    let r : Option (Fin (n+1)) := if ret then some 0 else none
    have hd := word_degree_nonzero (by omega : 1≤n) x h.1
    have hBlock := doubled_block_completion (wordAdj x) r hd k hk M (worstCover_finite_partial hF h k) hsize
    obtain ⟨hsum,hQ⟩ := quenched_moment_of_block (wordAdj x) r hd (2*k) (by omega)
      hBlock q (0,{0}) (by simp)
    let F : ℕ→ℝ≥0∞ := fun t=>wordCompleteMass x ret t * ENNReal.ofReal (((t:ℝ)/normalizedStepScale n)^q)
    have hF0 : F 0=0 := by simp [F,hq.ne']
    have heSum : (∑' t,F t)= ∑' t : ℕ,F (t+1) := by
      rw [tsum_eq_zero_add' (f:=F) ENNReal.summable,hF0,zero_add]
    change (∑' t,F t) ≤ _
    rw [heSum]
    have he (t : ℕ) : F (t+1) = ENNReal.ofReal
      ((((t+1:ℕ):ℝ)^q * hitAfter (wordAdj x) r (0,{0}) t) / normalizedStepScale n ^ q) := by
      unfold F wordCompleteMass
      rw [if_pos h,completeMass,div_pow]
      have hhit := hitAfter_nonneg (wordAdj x) r hd (0,{0}) t
      change ENNReal.ofReal (hitAfter (wordAdj x) r (0,{0}) t) *
        ENNReal.ofReal ((((t+1:ℕ):ℝ)^q)/normalizedStepScale n^q) = _
      rw [←ENNReal.ofReal_mul hhit]
      congr 1
      ring
    simp_rw [he]
    have hh (t : ℕ) : 0≤((((t+1:ℕ):ℝ)^q * hitAfter (wordAdj x) r (0,{0}) t) / normalizedStepScale n ^ q) :=
      div_nonneg (mul_nonneg (by positivity) (hitAfter_nonneg (wordAdj x) r hd _ t)) (by positivity)
    rw [←ENNReal.ofReal_tsum_of_nonneg hh (hsum.div_const _),tsum_div_const]
    apply ENNReal.ofReal_le_ofReal
    have hratio : (((2*k:ℕ):ℝ)/normalizedStepScale n)≤8*normalizedWorstMean x+4 := by
      unfold normalizedWorstMean
      have he := normalizedStepScale_one_le n
      apply (div_le_iff₀ hS).mpr
      push_cast
      have hN : (8*((worstCoverMean x).toReal / normalizedStepScale n)+4)*normalizedStepScale n =
          8*(worstCoverMean x).toReal+4*normalizedStepScale n := by field_simp [hS.ne']
      rw [hN]
      change 2*(k:ℝ)≤8*M+4*normalizedStepScale n
      linarith
    calc
      _ ≤ (((2*k:ℕ):ℝ)^q * momentConstant q)/normalizedStepScale n^q :=
        div_le_div_of_nonneg_right hQ (by positivity)
      _ = momentConstant q * ((((2*k:ℕ):ℝ)/normalizedStepScale n)^q) := by rw [div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio q) hC
  · simp only [wordCompleteMass,h,if_false]
    have hh : (∑' t : ℕ, (if t=0 then 1 else 0) *
       ENNReal.ofReal (((t:ℝ)/normalizedStepScale n)^q))=0 := by
      apply ENNReal.tsum_eq_zero.mpr
      intro t
      split <;> simp_all [hq.ne']
    rw [hh]
    exact zero_le _

#print axioms word_step_moment_le
end GWCover
