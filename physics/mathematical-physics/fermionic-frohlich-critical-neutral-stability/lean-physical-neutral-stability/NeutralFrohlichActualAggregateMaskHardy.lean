import NeutralFrohlichActualMaskGeometry

/-! Restore the squared norm of each frozen physical conditional fibre.
The conditional cutoff and cap estimates, including the all-anchor
cases, are actual theorems of R7–R10. Only the aggregate kinetic spin
LT and the physical marginal identities are analytical inputs here. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {E A β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype β] [MeasurableSpace A]

def aggregateNearest {n : ℕ} (a : Fin n → PhysSpace) (u : β → PhysSpace → E) : ℝ :=
  ∫ y,nearestAnchorWeight a y*aggregateMass u y

theorem actual_partition_integral_from_aggregate {n : ℕ}
    (ν : Measure A) (a : A → Fin n → PhysSpace) (u : A → β → PhysSpace → E)
    (mass : A → ℝ) (K q b : ℝ) (hK : 0<K) (hq : 0<q)
    (hb : 0≤b) (hbSmall : b≤1/64)
    (hmass : ∀ᵐ z ∂ν, 0≤mass z)
    (hfibres : ∀ᵐ z ∂ν, 0<mass z →
      Function.Injective (a z) ∧ (∀ j,ContDiff ℝ 1 (u z j)) ∧
      (∀ j,HasCompactSupport (u z j)) ∧
      (K/q^(2/3:ℝ))*(∫ y,aggregateMass (u z) y^(5/3:ℝ)) ≤ aggregateKinetic (u z))
    (hT : Integrable (fun z => mass z*aggregateKinetic (u z)) ν)
    (hP : Integrable (fun z => mass z*aggregateNearest (a z) (u z)) ν)
    (hA : Integrable (fun z => mass z*allAnchorInversePenalty (a z)) ν) :
    b*(∫ z,mass z*aggregateNearest (a z) (u z) ∂ν) -
      (conditionalCapConstant K 516*physicalCapConstant)*q*b^(5/2:ℝ)*
        (∫ z,mass z*allAnchorInversePenalty (a z) ∂ν)
      ≤ ∫ z,mass z*aggregateKinetic (u z) ∂ν := by
  let C := (conditionalCapConstant K 516*physicalCapConstant)*q*b^(5/2:ℝ)
  have hpt : ∀ᵐ z ∂ν,
      b*(mass z*aggregateNearest (a z) (u z)) -
        C*(mass z*allAnchorInversePenalty (a z)) ≤ mass z*aggregateKinetic (u z) := by
    filter_upwards [hmass,hfibres] with z hz hf
    by_cases hzero : mass z = 0
    · simp [hzero]
    · have h := hf (lt_of_le_of_ne hz (Ne.symm hzero))
      have hbound := aggregate_probe_bound_all_anchor_counts (a z) h.1 (u z)
        h.2.1 h.2.2.1 K q b hK hq hb hbSmall h.2.2.2
      change b*aggregateNearest (a z) (u z)-C*allAnchorInversePenalty (a z) ≤
        aggregateKinetic (u z) at hbound
      calc
        _ = mass z*(b*aggregateNearest (a z) (u z)-C*allAnchorInversePenalty (a z)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbound hz
  calc
    _ = ∫ z,b*(mass z*aggregateNearest (a z) (u z)) -
        C*(mass z*allAnchorInversePenalty (a z)) ∂ν := by
          rw [integral_sub (hP.const_mul b) (hA.const_mul C),integral_const_mul,integral_const_mul]
    _ ≤ _ := integral_mono_ae ((hP.const_mul b).sub (hA.const_mul C)) hT hpt

theorem actual_aggregate_spin_constant_nonneg (K : ℝ) (hK : 0<K) :
    0 ≤ conditionalCapConstant K 516*physicalCapConstant := by
  unfold conditionalCapConstant
  exact mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg (by linarith) _)) physicalCapConstant_nonneg

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Each mask has its true physical anchor count. The aggregate profiles
may have an arbitrary finite coefficient/particle index type (fixed here
across masks; unused coefficients can be zero). No conditional cutoff
or cap-moment hypothesis is accepted. Physical marginal/Fubini
identities remain explicit and the single normalized aggregate spin LT
is still analytical input. -/
structure AggregateMaskFibres (P : Measure Ω) (x : Ω → ι → PhysSpace)
    (T : ι → ℝ) (K q : ℝ) where
  n : Mask ι → ℕ
  e : ∀ σ : Mask ι, Fin (n σ) ≃ {j // j ∈ anchorSet σ}
  ν : Mask ι → Measure A
  a : ∀ σ : Mask ι, A → Fin (n σ) → PhysSpace
  u : Mask ι → A → β → PhysSpace → E
  mass : Mask ι → A → ℝ
  hmass : ∀ σ, ∀ᵐ z ∂(ν σ), 0≤mass σ z
  hfibre : ∀ σ, ∀ᵐ z ∂(ν σ), 0<mass σ z →
    Function.Injective (a σ z) ∧ (∀ j,ContDiff ℝ 1 (u σ z j)) ∧
    (∀ j,HasCompactSupport (u σ z j)) ∧
    (K/q^(2/3:ℝ))*(∫ y,aggregateMass (u σ z) y^(5/3:ℝ)) ≤ aggregateKinetic (u σ z)
  hP : ∀ σ, Integrable (fun X => probePenalty (reciprocalSquareWeights (x X)) σ) P
  hA : ∀ σ, Integrable (fun X => anchorPenalty (reciprocalSquareWeights (x X)) σ) P
  hFull : Integrable (fun X => totalPenalty (reciprocalSquareWeights (x X))) P
  hIT : ∀ σ, Integrable (fun z => mass σ z*aggregateKinetic (u σ z)) (ν σ)
  hIP : ∀ σ, Integrable (fun z => mass σ z*aggregateNearest (a σ z) (u σ z)) (ν σ)
  hIA : ∀ σ, Integrable (fun z => mass σ z*allAnchorInversePenalty (a σ z)) (ν σ)
  hProbes : ∀ σ, (∫ z,mass σ z*aggregateNearest (a σ z) (u σ z) ∂(ν σ)) =
    ∫ X,probePenalty (reciprocalSquareWeights (x X)) σ ∂P
  hAnchors : ∀ σ, (∫ z,mass σ z*allAnchorInversePenalty (a σ z) ∂(ν σ)) =
    ∫ X,anchorPenalty (reciprocalSquareWeights (x X)) σ ∂P
  hKinetic : ∀ σ, (∫ z,mass σ z*aggregateKinetic (u σ z) ∂(ν σ)) = probeKinetic T σ

theorem actual_all_spin_hardy_from_aggregate_masks
    (P : Measure Ω) (x : Ω → ι → PhysSpace) (T : ι → ℝ)
    (K q : ℝ) (hK : 0<K) (hq : 0<q)
    (D : AggregateMaskFibres (E:=E) (A:=A) (β:=β) P x T K q) :
    hardyConstant (conditionalCapConstant K 516*physicalCapConstant) q (1/64)*
      (∫ X,totalPenalty (reciprocalSquareWeights (x X)) ∂P) ≤ ∑ i,T i := by
  apply integrated_all_spin_nearest_neighbor_hardy P
    (fun X => reciprocalSquareWeights (x X)) T _ q (1/64)
    (actual_aggregate_spin_constant_nonneg K hK) hq.le (by norm_num) D.hP D.hA D.hFull
  intro b hb hbSmall σ
  have h := actual_partition_integral_from_aggregate (D.ν σ) (D.a σ) (D.u σ) (D.mass σ)
    K q b hK hq hb.le hbSmall (D.hmass σ) (D.hfibre σ) (D.hIT σ) (D.hIP σ) (D.hIA σ)
  rw [D.hProbes σ,D.hAnchors σ,D.hKinetic σ] at h
  exact h

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_partition_integral_from_aggregate
#print axioms NeutralFrohlichGram.actual_aggregate_spin_constant_nonneg
#print axioms NeutralFrohlichGram.actual_all_spin_hardy_from_aggregate_masks

