import AABPoissonMultiplicative
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 900000

def poissonTapeCount {X : Type*} (U : Set X) (s : PoissonRectangleSample X) : ℕ :=
  (Finset.univ.filter (fun i : Fin s.1 => s.2 i∈U)).card

theorem poissonTapeProduct_partition {X J : Type*} [Fintype J]
    (U : J→Set X) (z : J→ℝ) (p : PoissonRectangleSample X) :
    poissonTapeProduct (fun x => ∏ j : J, if x∈U j then z j else 1) p =
      ∏ j : J,(z j)^(poissonTapeCount (U j) p) := by
  unfold poissonTapeProduct poissonTapeCount
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Finset.prod_filter,Finset.prod_const]

theorem poisson_marked_disjoint_counts_pgf {X J : Type*} [MeasurableSpace X] [Fintype J]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (U : J→Set X) (hU : ∀ j, MeasurableSet (U j)) (hd : Set.PairwiseDisjoint Set.univ U)
    (z : J→ℝ) (h0 : ∀ j,0≤z j) (h1 : ∀ j,z j≤1) :
    (∫ p,∏ j : J,(z j)^(poissonTapeCount (U j) p) ∂poissonRectangleLaw r ν) =
      ∏ j : J,Real.exp ((r:ℝ)*(ν.real (U j))*(z j-1)) := by
  let f (x : X) := ∏ j : J, if x∈U j then z j else 1
  have hf : Measurable f := Finset.measurable_prod _ (fun j _ =>
    measurable_const.piecewise (hU j) measurable_const)
  have hf0 (x : X) : 0≤f x := by
    apply Finset.prod_nonneg
    intro j _
    split <;> simp [h0 j]
  have hf1 (x : X) : f x≤1 := by
    apply Finset.prod_le_one
    · intro j _
      split <;> simp [h0 j]
    · intro j _
      split <;> simp [h1 j]
  have hEq (x : X) :
      f x-1 = ∑ j : J, (U j).indicator (fun _ => z j-1) x := by
    by_cases hex : ∃ j,x∈U j
    · obtain ⟨j,hj⟩ := hex
      have hn (i : J) (hi : i≠j) : x∉U i :=
        fun H => Set.disjoint_left.mp (hd (Set.mem_univ _) (Set.mem_univ _) hi) H hj
      have hp : f x = z j := by
        unfold f
        rw [Finset.prod_eq_single j]
        · simp [hj]
        · intro i _ hi; simp [hn i hi]
        · simp
      rw [hp,Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ hi; simp [hn i hi]
      · simp
    · have H (i : J) : x∉U i := fun h => hex ⟨i,h⟩
      simp [f,H]
  have hfi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (hf0 x)] using hf1 x))
  have hgi (j : J) : Integrable ((U j).indicator (fun _ : X => z j-1)) ν :=
    (integrable_const _).indicator (hU j)
  have hInt : (∫ x,f x ∂ν)-1 = ∑ j : J,ν.real (U j)*(z j-1) := by
    have E : (∫ x,f x ∂ν)-1 = ∫ x,f x-1 ∂ν := by
      rw [integral_sub hfi (integrable_const 1)]
      simp
    rw [E]
    simp_rw [hEq]
    rw [integral_finset_sum _ (fun i _ => hgi i)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator (hU j),integral_const,smul_eq_mul]
    simp [Measure.real]
  simp_rw [← poissonTapeProduct_partition U z]
  rw [poisson_marked_product_law r ν f hf hf0 hf1,hInt,Finset.mul_sum,← Real.exp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms poisson_marked_disjoint_counts_pgf
end AABFluid
