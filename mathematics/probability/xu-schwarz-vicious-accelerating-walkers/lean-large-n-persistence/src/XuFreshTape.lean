import XuStrictPathMeet
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set
open scoped ENNReal
namespace XuLargeN

def FreshTape (Ω : Type*) : ℕ → Type _
  | 0 => PUnit
  | n+1 => Ω × FreshTape Ω n

instance freshTapeMeasurable (Ω : Type*) [MeasurableSpace Ω] :
    (n : ℕ) → MeasurableSpace (FreshTape Ω n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n+1 => by
    letI := freshTapeMeasurable Ω n
    exact inferInstanceAs (MeasurableSpace (Ω × FreshTape Ω n))

noncomputable def freshTapeLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    (n : ℕ) → Measure (FreshTape Ω n)
  | 0 => Measure.dirac PUnit.unit
  | n+1 => μ.prod (freshTapeLaw μ n)

instance freshTapeProbability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : ∀ n, IsProbabilityMeasure (freshTapeLaw μ n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac PUnit.unit))
  | n+1 => by
    letI := freshTapeProbability μ n
    exact Measure.prod.instIsProbabilityMeasure μ (freshTapeLaw μ n)

def freshTapeGood {Ω : Type*} (B : Ω → ℝ → ℝ) (δ : ℝ) :
    (n : ℕ) → (ℝ × ℝ) → FreshTape Ω n → Prop
  | 0, _, _ => True
  | n+1, z, (ω,tail) =>
      blockGood δ z (B ω) ∧ freshTapeGood B δ n (blockEnd δ z (B ω)) tail

theorem measurable_freshTapeGood {Ω : Type*} [MeasurableSpace Ω] (B : Ω → ℝ → ℝ) (δ : ℝ)
    (hB : Measurable (fun p : Ω × ℝ => B p.1 p.2)) (hc : ∀ ω, Continuous (B ω)) :
    ∀ n, MeasurableSet {p : (ℝ × ℝ) × FreshTape Ω n | freshTapeGood B δ n p.1 p.2} := by
  intro n
  induction n with
  | zero => simp [freshTapeGood]
  | succ n ih =>
    let A := (ℝ × ℝ) × (Ω × FreshTape Ω n)
    let a : A → ℝ := fun p => p.1.1
    let b : A → ℝ := fun p => p.1.2
    let W : A × ℝ → ℝ := fun p => B p.1.2.1 p.2
    have ha : Measurable a := measurable_fst.comp measurable_fst
    have hb : Measurable b := measurable_snd.comp measurable_fst
    have hW : Measurable W := hB.comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have hG := measurable_physical_return δ ha hb hW (fun p => hc p.2.1)
    have hEnd := (measurable_physicalPosition δ ha hb (T := fun _ => 1) measurable_const hW).prodMk
      (measurable_physicalVelocity δ hb (T := fun _ => 1) measurable_const hW)
    exact hG.inter (ih.preimage (hEnd.prodMk (measurable_snd.comp measurable_snd)))

theorem freshTapeGood_mass_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (δ : ℝ)
    (hB : Measurable (fun p : Ω × ℝ => B p.1 p.2)) (hc : ∀ ω, Continuous (B ω)) :
    ∀ n z, freshTapeLaw μ n {w | freshTapeGood B δ n z w} = blockSurvival μ B δ n z := by
  classical
  intro n
  induction n with
  | zero => intro z; simp [freshTapeGood, blockSurvival, freshTapeLaw]
  | succ n ih =>
    intro z
    have hs : MeasurableSet {w : FreshTape Ω (n+1) | freshTapeGood B δ (n+1) z w} :=
      (measurable_freshTapeGood B δ hB hc (n+1)).preimage (measurable_const.prodMk measurable_id)
    letI := freshTapeProbability μ n
    change (μ.prod (freshTapeLaw μ n)) _ = _
    rw [Measure.prod_apply hs]
    simp only [blockSurvival]
    apply lintegral_congr
    intro ω
    have hsec : Prod.mk ω ⁻¹' {w : FreshTape Ω (n+1) | freshTapeGood B δ (n+1) z w} =
        {w : FreshTape Ω n | blockGood δ z (B ω) ∧ freshTapeGood B δ n (blockEnd δ z (B ω)) w} := rfl
    rw [hsec]
    by_cases hω : blockGood δ z (B ω)
    · simpa [hω,Set.indicator] using ih (blockEnd δ z (B ω))
    · simp [hω,Set.indicator]


def blockEvent {Ω : Type*} (B : Ω → ℝ → ℝ) (δ : ℝ) (z : ℝ × ℝ)
    (w : ℝ → ℝ) (n : ℕ) (T : ℝ) : Prop :=
  ∀ k : ℕ, k < n →
    KineticBoxReturn (fun s => physicalPosition δ z.1 z.2 w (T+k+s))
      (fun s => physicalVelocity δ z.2 w (T+k+s))

def hasCanonicalBlocks {Ω : Type*} (B : Ω → ℝ → ℝ) (w : ℝ → ℝ) :
    (n : ℕ) → ℝ → FreshTape Ω n → Prop
  | 0, _, _ => True
  | n+1, T, (ω, tail) =>
      B ω = restartTape w T ∧ hasCanonicalBlocks B w n (T+1) tail

theorem freshTapeGood_eq_actual_blocks {Ω : Type*} (B : Ω → ℝ → ℝ) (δ : ℝ)
    (z : ℝ × ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    ∀ n T (tw : FreshTape Ω n), hasCanonicalBlocks B w n T tw →
    (freshTapeGood B δ n (physicalPosition δ z.1 z.2 w T, physicalVelocity δ z.2 w T) tw ↔
      blockEvent B δ z w n T) := by
  intro n
  induction n with
  | zero => intros; simp [blockEvent,freshTapeGood]
  | succ n ih =>
    intro T tw ht
    rcases tw with ⟨ω, tail⟩
    rcases ht with ⟨hω, ht⟩
    have he : blockEnd δ (physicalPosition δ z.1 z.2 w T,
         physicalVelocity δ z.2 w T) (B ω) =
        (physicalPosition δ z.1 z.2 w (T+1), physicalVelocity δ z.2 w (T+1)) := by
      unfold blockEnd
      rw [hω, physicalVelocity_restart δ z.2 T 1 hw, physicalPosition_restart δ z.1 z.2 T 1 hw]
    rw [freshTapeGood, he, ih (T+1) tail ht, hω,
      ← consecutive_good_iff_restart δ z T hw]
    constructor
    · rintro ⟨h0, hTail⟩ k hk
      rcases k with _ | k
      · simpa using h0
      · simpa [Nat.cast_succ, add_assoc, add_comm (1:ℝ)] using hTail k (by omega)
    · intro H
      constructor
      · simpa using H 0 (by omega)
      · intro k hk
        simpa [Nat.cast_succ, add_assoc, add_comm (1:ℝ)] using H (k+1) (by omega)


theorem physical_multi_block_probability {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ)
    (B : Ω → ℝ → ℝ) (W : Γ → ℝ → ℝ) (δ : ℝ) (z : ℝ × ℝ)
    (hBc : ∀ ω, Continuous (B ω)) (hWc : ∀ ω, Continuous (W ω))
    (hW0 : ∀ ω, W ω 0 = 0)
    (hBM : Measurable (fun x : Ω × ℝ => B x.1 x.2))
    (hCM : SymmetricBrownianShiftBound μ B) (hd : δ ∈ Icc (0:ℝ) 1)
    (hz : returnBox z) (p : ℝ≥0∞)
    (hp : p ≤ ENNReal.ofReal (Real.exp (-(25:ℝ)/2)) * μ {ω | SymmetricTube (B ω)})
    (n : ℕ) (D : Γ → FreshTape Ω n) (hD : Measurable D)
    (hcut : ∀ ω, hasCanonicalBlocks B (W ω) n 0 (D ω))
    (hIID : Measure.map D ν = freshTapeLaw μ n) :
    p^n ≤ ν {ω | blockEvent B δ z (W ω) n 0} := by
  have hs : MeasurableSet {w : FreshTape Ω n | freshTapeGood B δ n z w} :=
    (measurable_freshTapeGood B δ hBM hBc n).preimage (measurable_const.prodMk measurable_id)
  have he : {ω | blockEvent B δ z (W ω) n 0} =
      D ⁻¹' {w | freshTapeGood B δ n z w} := by
    ext ω
    have h := freshTapeGood_eq_actual_blocks B δ z (hWc ω) n 0 (D ω) (hcut ω)
    have hx : physicalPosition δ z.1 z.2 (W ω) 0 = z.1 := by simp [physicalPosition]
    have hv : physicalVelocity δ z.2 (W ω) 0 = z.2 := by
      simp [physicalVelocity,tubeVelocityError,hW0]
    rw [hx,hv] at h
    simpa using h.symm
  rw [he,← Measure.map_apply hD hs,hIID,freshTapeGood_mass_eq μ B δ hBM hBc]
  apply blockSurvival_lower μ B δ hBc hCM hd _ p hp n z hz
  intro z
  exact measurable_physical_return δ measurable_const measurable_const hBM hBc

end XuLargeN
