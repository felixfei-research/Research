import NeutralFrohlichActualAggregateProbe

/-! Actual normalized aggregate probe bound for every finite anchor
count, including zero and one; the absent anchor-anchor penalty is
literal zero. This is suitable for the Bernoulli masking step without
assuming each random partition contains at least two anchors. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

def allAnchorInversePenalty {n : ℕ} (a : Fin n → PhysSpace) : ℝ :=
  if h : 2≤n then
    letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h
    ∑ i,(nearestSeparation a i)⁻¹^2
  else 0

theorem singleton_nearest_anchor_weight (a : Fin 1→PhysSpace) (x : PhysSpace) :
    nearestAnchorWeight a x = (dist x (a 0))⁻¹^2 := by
  have h : x∈actualVoronoi a (0:Fin 1) := by
    constructor
    · intro j
      rw [show j=0 from Subsingleton.elim _ _]
    · intro j hj
      exact False.elim ((not_lt_of_ge (Fin.zero_le j)) hj)
  exact nearest_anchor_weight_at_cell a 0 x h

theorem aggregate_all_anchor_nearest_integrable {n : ℕ}
    (a : Fin n→PhysSpace) (ha : Function.Injective a) (u : ι→PhysSpace→E)
    (hu : ∀ i,ContDiff ℝ 1 (u i)) (hc : ∀ i,HasCompactSupport (u i)) :
    Integrable (fun x => nearestAnchorWeight a x*aggregateMass u x) volume := by
  by_cases h : 2≤n
  · letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h
    exact aggregate_nearest_integrable a ha u hu hc
  · have hn : n=0∨n=1 := by omega
    rcases hn with rfl|rfl
    · simp [nearestAnchorWeight,Finset.sum_empty]
    · simp_rw [singleton_nearest_anchor_weight]
      exact (aggregate_single_anchor_Hardy (a 0) u hu hc 0 (by norm_num) (by norm_num)).1

theorem aggregate_probe_bound_all_anchor_counts {n : ℕ}
    (a : Fin n→PhysSpace) (ha : Function.Injective a) (u : ι→PhysSpace→E)
    (hu : ∀ i,ContDiff ℝ 1 (u i)) (hc : ∀ i,HasCompactSupport (u i))
    (K q b : ℝ) (hK : 0<K) (hq : 0<q) (hb : 0≤b) (hbSmall : b≤1/64)
    (hLT : (K/q^(2/3:ℝ))*(∫ x,aggregateMass u x^(5/3:ℝ)) ≤ aggregateKinetic u) :
    b*(∫ x,nearestAnchorWeight a x*aggregateMass u x) -
      (conditionalCapConstant K 516*physicalCapConstant)*q*b^(5/2:ℝ)*allAnchorInversePenalty a
      ≤ aggregateKinetic u := by
  by_cases h : 2≤n
  · letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h
    simpa [allAnchorInversePenalty,h] using aggregate_probe_bound_from_LT a ha u hu hc K q b hK hq hb hbSmall hLT
  · have hn : n=0∨n=1 := by omega
    rcases hn with rfl|rfl
    · simpa [allAnchorInversePenalty,nearestAnchorWeight,Finset.sum_empty] using aggregate_kinetic_nonneg u
    · have hb' : b≤1/4 := by linarith
      simpa [allAnchorInversePenalty,singleton_nearest_anchor_weight] using
        (aggregate_single_anchor_Hardy (a 0) u hu hc b hb hb').2
end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.singleton_nearest_anchor_weight
#print axioms NeutralFrohlichGram.aggregate_all_anchor_nearest_integrable
#print axioms NeutralFrohlichGram.aggregate_probe_bound_all_anchor_counts
