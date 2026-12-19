import AABPoissonSquareExpectation
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid

def strictScoreSum {X : Type*} [DecidableEq X] (clock : X → ℝ)
    (score : X → Finset X → ℝ) (past : Finset X) : ℝ :=
  ∑ x ∈ past, score x (past.filter (fun y => clock y < clock x))

def strictScoreCompensator {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (r : ℝ≥0) (ν : Measure X) (clock : X → ℝ)
    (score : X → Finset X → ℝ) (t : ℝ) (past : Finset X) : ℝ :=
  (r:ℝ) * ∫ y, if clock y < t then score y (past.filter (fun z => clock z < clock y))
      else 0 ∂ν

def strictScoreCentered {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (r : ℝ≥0) (ν : Measure X) (clock : X → ℝ)
    (score : X → Finset X → ℝ) (t : ℝ) (past : Finset X) : ℝ :=
  strictScoreSum clock score past - strictScoreCompensator r ν clock score t past

def poissonMixedScore {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (r : ℝ≥0) (ν : Measure X) (clock : X → ℝ) (score : X → Finset X → ℝ)
    (k : ℕ) (p : X × (Fin k → X)) : ℝ :=
  let past := strictMarkedHistory clock p.2 (clock p.1)
  strictScoreCentered r ν clock score (clock p.1) past * score p.1 past

theorem poisson_mixed_score_bound {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (clock : X → ℝ)
    (score : X → Finset X → ℝ) {B : ℝ} (hB : 0≤B) (hscore : ∀ x past, ‖score x past‖≤B)
    (k : ℕ) (p : X × (Fin k → X)) :
    ‖poissonMixedScore r ν clock score k p‖ ≤ (B^2*(1+(r:ℝ)))*((k:ℝ)+1) := by
  let past := strictMarkedHistory clock p.2 (clock p.1)
  have hc : past.card≤k := by
    change ((Finset.univ.filter (fun i => clock (p.2 i)<clock p.1)).image p.2).card≤k
    apply Finset.card_image_le.trans
    have hc := Finset.card_le_card (Finset.filter_subset (fun i : Fin k => clock (p.2 i)<clock p.1) Finset.univ)
    simpa using hc
  have hs : ‖strictScoreSum clock score past‖ ≤ (k:ℝ)*B := by
    unfold strictScoreSum
    refine (norm_sum_le _ _).trans ?_
    exact (Finset.sum_le_sum (fun x _ => hscore x _)).trans
      (by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc : (past.card:ℝ)≤k) hB)
  have hi : ‖∫ y, if clock y < clock p.1 then score y (past.filter (fun z => clock z < clock y))
      else 0 ∂ν‖ ≤ B := by
    have hq : ∀ᵐ y ∂ν, ‖if clock y < clock p.1 then
        score y (past.filter (fun z => clock z < clock y)) else 0‖ ≤ B := by
      apply ae_of_all
      intro y
      split_ifs
      · apply hscore
      · simpa using hB
    simpa [Measure.real] using norm_integral_le_of_norm_le_const hq
  have hr : 0≤(r:ℝ) := r.coe_nonneg
  change ‖strictScoreCentered r ν clock score (clock p.1) past * score p.1 past‖ ≤ _
  rw [norm_mul]
  have hm : ‖strictScoreCentered r ν clock score (clock p.1) past‖ ≤ (k:ℝ)*B+(r:ℝ)*B := by
    unfold strictScoreCentered strictScoreCompensator
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Real.norm_of_nonneg hr]
    exact add_le_add hs (mul_le_mul_of_nonneg_left hi hr)
  refine (mul_le_mul hm (hscore _ _) (norm_nonneg _) (by positivity)).trans ?_
  have hk : 0≤(k:ℝ) := by positivity
  have hN : 0≤B^2*(1+(r:ℝ)*(k:ℝ)) := by positivity
  nlinarith only [hN]

theorem genuine_poisson_mixed_past_cancellation {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (clock : X → ℝ)
    (score : X → Finset X → ℝ) {B : ℝ} (hB : 0≤B) (hscore : ∀ x past, ‖score x past‖≤B)
    (hm : ∀ k, Measurable (poissonMixedScore r ν clock score k)) :
    poissonRectangleExpected r ν (fun k x => ∑ i : Fin k,
      poissonMixedScore r ν clock score k (x i,x)) =
      poissonRectangleExpected r ν (fun k x => (r:ℝ)*∫ y,
        poissonMixedScore r ν clock score k (y,x) ∂ν) := by
  let G := poissonMixedScore r ν clock score
  have hGB := poisson_mixed_score_bound r ν clock score hB hscore
  have hg (k : ℕ) : Integrable (G k) (ν.prod (Measure.pi fun _ : Fin k => ν)) :=
    Integrable.of_bound (hm k).aestronglyMeasurable _ (ae_of_all _ (hGB k))
  have hs (k : ℕ) (x : Fin k → X) :
      (∑ i : Fin k,G k (x i,x)) = actualMarkedPointSum G k x := by
    cases k with
    | zero => simp [actualMarkedPointSum]
    | succ k =>
      unfold actualMarkedPointSum
      apply Finset.sum_congr rfl
      intro i _
      simp only [G,poissonMixedScore,strictMarkedHistory_delete_current]
  change poissonRectangleExpected r ν (fun k x => ∑ i : Fin k, G k (x i,x)) = _
  simp_rw [hs]
  rw [poissonRectangle_mecke_linear r ν G hg (by positivity) hGB]
  unfold poissonRectangleExpected
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [integral_prod_symm _ (hg k), integral_const_mul]
  change (r:ℝ) * (poissonPMFReal r k * _) = poissonPMFReal r k * ((r:ℝ)*_)
  ring

#print axioms genuine_poisson_mixed_past_cancellation
#print axioms poisson_mixed_score_bound
end AABFluid
