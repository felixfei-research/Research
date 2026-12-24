import CriticalRange.ActualCenteredMaximalTransfer
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# The literal critical-fBM centered maximal input from Mathlib's five-ball lemma

This standalone source proves the existing rational positive-radius, open-ball
weak (1,1) premise with coefficient 5^d. It does not change the occupation
endpoint or discharge its external Pitt or HLY inputs.
-/

open Set MeasureTheory
open scoped ENNReal

namespace CriticalRange
noncomputable section

private def centeredHLRationalWitness (d : ℕ)
    (f : CriticalSpatial d → ℝ≥0∞) (a : ℝ≥0∞) (R : ℝ)
    (x : CriticalSpatial d) (q : ℚ) : Prop :=
  0 < (q : ℝ) ∧ (q : ℝ) ≤ R ∧
    a < (∫⁻ z in Metric.ball x (q : ℝ), f z ∂volume) / criticalBallVolume d (q : ℝ)

private def centeredHLTruncatedLevel (d : ℕ)
    (f : CriticalSpatial d → ℝ≥0∞) (a : ℝ≥0∞) (R : ℝ) : Set (CriticalSpatial d) :=
  {x | ∃ q : ℚ, centeredHLRationalWitness d f a R x q}

private theorem centeredHLClosedFiveBallVolume (d : ℕ)
    (x : CriticalSpatial d) {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall x (5 * r)) =
      (5 : ℝ≥0∞)^d * volume (Metric.ball x r) := by
  have hfive : (0 : ℝ) ≤ 5 := by norm_num
  have hc : volume (Metric.closedBall x (5 * r)) =
      ENNReal.ofReal ((5 * r)^d) * criticalBallVolume d 1 := by
    simpa only [criticalBallVolume, finrank_euclideanSpace, Fintype.card_fin] using
      Measure.addHaar_closedBall (volume : Measure (CriticalSpatial d)) x
        (mul_nonneg hfive hr.le)
  have hp : ENNReal.ofReal ((5 : ℝ)^d) = (5 : ℝ≥0∞)^d := by
    rw [ENNReal.ofReal_pow hfive d]
    norm_num
  rw [hc, critical_ball_volume_scale d x hr, mul_pow,
    ENNReal.ofReal_mul (pow_nonneg hfive d), hp, mul_assoc]

private theorem centeredHLTruncatedWeakBound (d : ℕ)
    (f : CriticalSpatial d → ℝ≥0∞) (a : ℝ≥0∞) (ha : 0 < a) (haTop : a ≠ ∞)
    (R : ℝ) :
    volume (centeredHLTruncatedLevel d f a R) ≤
      (5 : ℝ≥0∞)^d * (∫⁻ z, f z ∂volume) / a := by
  classical
  let I := CriticalSpatial d × ℚ
  let x : I → CriticalSpatial d := Prod.fst
  let r : I → ℝ := fun p => (p.2 : ℝ)
  let t : Set I := {p | centeredHLRationalWitness d f a R p.1 p.2}
  let B : I → Set (CriticalSpatial d) := fun p => Metric.ball (x p) (r p)
  let C : I → Set (CriticalSpatial d) := fun p => Metric.closedBall (x p) (5 * r p)
  have hR (p : I) (hp : p ∈ t) : r p ≤ R := hp.2.1
  have hr (p : I) (hp : p ∈ t) : 0 < r p := hp.1
  obtain ⟨u, hut, hclosed, hlarge⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      t x r R hR (5 : ℝ) (by norm_num)
  have hdisj : u.PairwiseDisjoint B :=
    hclosed.mono (fun _ => Metric.ball_subset_closedBall)
  have hu : u.Countable := hdisj.countable_of_isOpen
    (fun _ _ => Metric.isOpen_ball) (fun p hp => ⟨x p, Metric.mem_ball_self (hr p (hut hp))⟩)
  have hcover : centeredHLTruncatedLevel d f a R ⊆ ⋃ p ∈ u, C p := by
    intro y hy
    change ∃ q : ℚ, centeredHLRationalWitness d f a R y q at hy
    obtain ⟨q, hq⟩ := hy
    let p : I := (y, q)
    have hp : p ∈ t := hq
    obtain ⟨b, hb, hpb⟩ := hlarge p hp
    have hym : y ∈ Metric.closedBall (x p) (r p) :=
      Metric.mem_closedBall_self (hr p hp).le
    exact mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨hb, hpb hym⟩⟩
  have hC (p : u) : volume (C p.1) = (5 : ℝ≥0∞)^d * volume (B p.1) :=
    centeredHLClosedFiveBallVolume d (x p.1) (hr p.1 (hut p.2))
  have hsmall (p : u) : volume (B p.1) * a ≤ ∫⁻ z in B p.1, f z ∂volume := by
    have hp : p.1 ∈ t := hut p.2
    have hq : a < (∫⁻ z in B p.1, f z ∂volume) / criticalBallVolume d (r p.1) :=
      hp.2.2
    have hv₀ := (critical_ball_volume_pos d (hr p.1 hp)).ne'
    have hvTop := critical_ball_volume_ne_top d (r p.1)
    have h₀ : a * criticalBallVolume d (r p.1) ≤ ∫⁻ z in B p.1, f z ∂volume :=
      (ENNReal.le_div_iff_mul_le (Or.inl hv₀) (Or.inl hvTop)).1 hq.le
    change volume (Metric.ball (x p.1) (r p.1)) * a ≤ ∫⁻ z in B p.1, f z ∂volume
    rw [critical_ball_volume_at_center, mul_comm _ a]
    exact h₀
  apply (ENNReal.le_div_iff_mul_le (Or.inl ha.ne') (Or.inl haTop)).2
  have hcov : volume (centeredHLTruncatedLevel d f a R) ≤ ∑' p : u, volume (C p.1) :=
    (measure_mono hcover).trans (measure_biUnion_le volume hu C)
  calc
    volume (centeredHLTruncatedLevel d f a R) * a ≤ (∑' p : u, volume (C p.1)) * a :=
      mul_le_mul_right' hcov a
    _ = ((5 : ℝ≥0∞)^d * ∑' p : u, volume (B p.1)) * a := by
      simp only [hC, ENNReal.tsum_mul_left]
    _ = (5 : ℝ≥0∞)^d * ∑' p : u, volume (B p.1) * a := by
      rw [mul_assoc, ENNReal.tsum_mul_right]
    _ ≤ (5 : ℝ≥0∞)^d * ∑' p : u, ∫⁻ z in B p.1, f z ∂volume :=
      mul_le_mul_left' (ENNReal.tsum_le_tsum hsmall) _
    _ = (5 : ℝ≥0∞)^d * ∫⁻ z in ⋃ p ∈ u, B p, f z ∂volume := by
      rw [lintegral_biUnion (μ := volume) hu (fun _ _ => measurableSet_ball) hdisj f]
    _ ≤ (5 : ℝ≥0∞)^d * ∫⁻ z, f z ∂volume :=
      mul_le_mul_left' (setLIntegral_le_lintegral _ _) _

/-- The exact centered Hardy–Littlewood premise, now supplied by Mathlib's
topological five-ball selection. Truncating witness radii does not truncate the
conclusion: their increasing union is the literal rational maximal superlevel. -/
theorem literal_centered_maximal_weak_one_one_vitali (d : ℕ) :
    ClassicalCenteredHardyLittlewoodWeakOneOne d ((5 : ℝ≥0∞)^d) := by
  intro f _hf _hfTop a ha haTop
  let S : ℕ → Set (CriticalSpatial d) := fun n => centeredHLTruncatedLevel d f a (n : ℝ)
  have hmono : Monotone S := by
    intro n m hnm x hx
    obtain ⟨q, hq, hqn, hav⟩ := hx
    exact ⟨q, hq, hqn.trans (Nat.cast_le.mpr hnm), hav⟩
  have hS : {x | a < actualRationalCenteredMaximal d f x} = ⋃ n, S n := by
    ext x
    constructor
    · intro hx
      change a < actualRationalCenteredMaximal d f x at hx
      unfold actualRationalCenteredMaximal at hx
      obtain ⟨q, hq⟩ := lt_iSup_iff.1 hx
      obtain ⟨hq₀, hav⟩ := lt_iSup_iff.1 hq
      obtain ⟨n, hn⟩ := exists_nat_ge (q : ℝ)
      exact mem_iUnion.2 ⟨n, ⟨q, hq₀, hn, hav⟩⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      obtain ⟨q, hq₀, _, hav⟩ := hn
      change a < actualRationalCenteredMaximal d f x
      unfold actualRationalCenteredMaximal
      exact lt_iSup_iff.2 ⟨q, lt_iSup_iff.2 ⟨hq₀, hav⟩⟩
  rw [hS, hmono.measure_iUnion]
  exact iSup_le (fun n => centeredHLTruncatedWeakBound d f a ha haTop (n : ℝ))

/-- The certificate also supplies the finite W ≥ 1 expected by the sealed
occupation theorem. This lemma makes no claim about the Pitt or HLY premises. -/
theorem literal_centered_maximal_has_weak_one_one_vitali (d : ℕ) :
    ∃ W : ℝ≥0∞, 1 ≤ W ∧ W ≠ ∞ ∧ ClassicalCenteredHardyLittlewoodWeakOneOne d W := by
  refine ⟨(5 : ℝ≥0∞)^d, one_le_pow₀ (by norm_num), ?_,
    literal_centered_maximal_weak_one_one_vitali d⟩
  exact ENNReal.pow_ne_top (by norm_num : (5 : ℝ≥0∞) ≠ ∞)

end
end CriticalRange
