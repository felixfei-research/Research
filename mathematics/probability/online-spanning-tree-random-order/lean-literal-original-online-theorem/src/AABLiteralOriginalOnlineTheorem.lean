import AABRankMain
import AABRankIndependentPolicySeed
import AABPoissonFiniteUniversalUpper

open MeasureTheory Filter OnlineTreeControl
open scoped ENNReal Topology
noncomputable section
namespace AABFluid

/-- Original rank-only complete-graph and independently randomized physical Poisson
online spanning-tree costs have the same finite limit. The bracket uses the
manuscript's (A=4/η), not the auxiliary random-order repair constant. -/
theorem literal_rank_and_seeded_poisson_shared_limit {R : Type*} [MeasurableSpace R]
    (ρ : Measure R) [IsProbabilityMeasure ρ] :
    ∃ L : ℝ, 0≤L ∧ Tendsto AABRank.rankOnlyValue atTop (𝓝 L) ∧
      Tendsto (genuineSeededPoissonOnlineCost ρ) atTop (𝓝 L) ∧
      ∀ (K : ℕ), 1≤K → ∀ {η M : ℝ}, 0<η → η<1 → 0<M →
        let J := continuousValue K (1-η) M (4/η)
        (1-η)*J/(1+(4/η)/M)≤L ∧ L≤J+(4/η)/K := by
  rw [AABRank.literal_D_eq_raw]
  exact raw_clock_and_seeded_poisson_shared_limit ρ

/-- Finite unit-horizon bound, on the same independent-seed class as the Poisson
part of the convergence theorem. -/
theorem literal_seeded_poisson_value_at_most_four {R : Type*} [MeasurableSpace R]
    (ρ : Measure R) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 2≤n) :
    genuinePoissonSeededValue ρ hn 1 ≤ 4 := by
  rw [independent_seed_preserves_poisson_unrestricted_value]
  exact genuinePoissonUnrestrictedValue_unit_le_four hn

/-- One finite limit with both original model convergence claims, the printed
interval for each finite control problem, and vanishing interval width along
every parameter sequence specified in the manuscript. -/
theorem literal_original_online_theorem {R : Type*} [MeasurableSpace R]
    (ρ : Measure R) [IsProbabilityMeasure ρ] :
    ∃ L : ℝ,
      0≤L ∧
      Tendsto AABRank.rankOnlyValue atTop (𝓝 L) ∧
      Tendsto (genuineSeededPoissonOnlineCost ρ) atTop (𝓝 L) ∧
      (∀ (K : ℕ), 1≤K → ∀ {η M : ℝ}, 0<η → η<1 → 0<M →
        let J := continuousValue K (1-η) M (4/η)
        (1-η)*J/(1+(4/η)/M)≤L ∧ L≤J+(4/η)/K) ∧
      ∀ (K : ℕ→ℕ) (η M : ℕ→ℝ),
        (∀ᶠ n in atTop, 1≤K n ∧ 0<η n ∧ η n<1 ∧ 0<M n) →
        Tendsto η atTop (𝓝 0) →
        Tendsto (fun n => (K n:ℝ)*η n) atTop atTop →
        Tendsto (fun n => M n*η n) atTop atTop →
        Tendsto (fun n => poissonOriginalBracketWidth (K n) (η n) (M n)) atTop (𝓝 0) := by
  obtain ⟨L,hL,hD,hF,hE⟩ := literal_rank_and_seeded_poisson_shared_limit ρ
  exact ⟨L,hL,hD,hF,hE,poissonOriginalBracketWidth_tendsto_zero hE⟩

/-- Certified rational time/control grid for the exact continuous value occurring
in the original-model interval. -/
theorem literal_online_rational_enclosure (K : ℕ) (η M ε : ℚ)
    (hη : 0<η) (hη1 : η<1) (hM : 0<M) (hε : 0<ε) :
    let A : ℚ := 4/η
    let q := certifiedGridValue K (1-η) M A ε
    let r := certifiedRadius K (1-η) M A ε
    0 ≤ r ∧ 2*r < ε ∧
      ((q-r:ℚ):ℝ) ≤ continuousValue K (1-(η:ℝ)) (M:ℝ) (4/(η:ℝ)) ∧
      continuousValue K (1-(η:ℝ)) (M:ℝ) (4/(η:ℝ)) ≤ ((q+r:ℚ):ℝ) :=
  poissonOnlineControl_rational_enclosure K η M ε hη hη1 hM hε

/-- The full original common-limit statement with arbitrary independent policy
randomness in *both* models. The probability spaces need not be the same. -/
theorem literal_original_online_theorem_independent_seeds
    {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
    (σ : Measure S) [IsProbabilityMeasure σ] (ρ : Measure R) [IsProbabilityMeasure ρ] :
    ∃ L : ℝ,
      0≤L ∧
      Tendsto (AABRank.rankIndependentSeedValue σ) atTop (𝓝 L) ∧
      Tendsto (genuineSeededPoissonOnlineCost ρ) atTop (𝓝 L) ∧
      (∀ (K : ℕ), 1≤K → ∀ {η M : ℝ}, 0<η → η<1 → 0<M →
        let J := continuousValue K (1-η) M (4/η)
        (1-η)*J/(1+(4/η)/M)≤L ∧ L≤J+(4/η)/K) ∧
      ∀ (K : ℕ→ℕ) (η M : ℕ→ℝ),
        (∀ᶠ n in atTop, 1≤K n ∧ 0<η n ∧ η n<1 ∧ 0<M n) →
        Tendsto η atTop (𝓝 0) →
        Tendsto (fun n => (K n:ℝ)*η n) atTop atTop →
        Tendsto (fun n => M n*η n) atTop atTop →
        Tendsto (fun n => poissonOriginalBracketWidth (K n) (η n) (M n)) atTop (𝓝 0) := by
  rw [funext (AABRank.independent_seed_preserves_rank_value σ)]
  exact literal_original_online_theorem ρ

#print axioms literal_original_online_theorem_independent_seeds
#print axioms literal_rank_and_seeded_poisson_shared_limit
#print axioms literal_seeded_poisson_value_at_most_four
#print axioms literal_original_online_theorem
#print axioms literal_online_rational_enclosure
end AABFluid
