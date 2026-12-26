import NeutralFrohlichActualPhysicalKinetic

/-! Actual finite collections of physical smooth Hilbert-valued probes.
Sum the Hardy localization bound before applying the ONE spin-sensitive
LT inequality on the total density, not a fictitious separate LT bound
on every profile. Includes true zero and singleton anchor cases. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

def aggregateMass (u : ι→PhysSpace→E) (x : PhysSpace) : ℝ :=
  ∑ i,physicalMassDensity (u i) x

def aggregateKineticDensity (u : ι→PhysSpace→E) (x : PhysSpace) : ℝ :=
  ∑ i,physicalCoordinateKinetic (u i) x

def aggregateKinetic (u : ι→PhysSpace→E) : ℝ :=
  ∫ x,aggregateKineticDensity u x

omit [InnerProductSpace ℝ E] in
theorem aggregate_mass_nonneg (u : ι→PhysSpace→E) (x : PhysSpace) : 0≤aggregateMass u x := by
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem aggregate_kinetic_nonneg (u : ι→PhysSpace→E) : 0≤aggregateKinetic u := by
  unfold aggregateKinetic aggregateKineticDensity physicalCoordinateKinetic
  exact integral_nonneg fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

omit [InnerProductSpace ℝ E] in
theorem aggregate_mass_continuous (u : ι→PhysSpace→E) (hu : ∀ i,Continuous (u i)) :
    Continuous (aggregateMass u) :=
  continuous_finset_sum _ fun i _ => (hu i).norm.pow 2

theorem aggregate_mass_compactSupport (u : ι→PhysSpace→E) (hc : ∀ i,HasCompactSupport (u i)) :
    HasCompactSupport (aggregateMass u) := by
  classical
  have h (s : Finset ι) : HasCompactSupport (fun x => ∑ i ∈ s,physicalMassDensity (u i) x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      apply HasCompactSupport.of_support_subset_isCompact (K := (∅ : Set PhysSpace)) isCompact_empty
      intro x hx
      exact False.elim (hx rfl)
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (physical_mass_compactSupport (u i) (hc i)).add ih
  exact h Finset.univ

theorem aggregate_mass_integrable (u : ι→PhysSpace→E) (hu : ∀ i,Continuous (u i))
    (hc : ∀ i,HasCompactSupport (u i)) :
    Integrable (aggregateMass u) volume :=
  (aggregate_mass_continuous u hu).integrable_of_hasCompactSupport (aggregate_mass_compactSupport u hc)

theorem aggregate_mass_LiebThirring_integrable (u : ι→PhysSpace→E) (hu : ∀ i,Continuous (u i))
    (hc : ∀ i,HasCompactSupport (u i)) :
    Integrable (fun x => aggregateMass u x^(5/3:ℝ)) volume := by
  exact ((aggregate_mass_continuous u hu).rpow_const (p := (5/3:ℝ))
    (by intro x; right; norm_num)).integrable_of_hasCompactSupport
    ((aggregate_mass_compactSupport u hc).rpow_const (by norm_num))

theorem aggregate_kinetic_integrable (u : ι→PhysSpace→E) (hu : ∀ i,ContDiff ℝ 1 (u i))
    (hc : ∀ i,HasCompactSupport (u i)) :
    Integrable (aggregateKineticDensity u) volume :=
  integrable_finset_sum _ fun i _ => actual_coordinate_kinetic_integrable (u i) (hu i) (hc i)

theorem aggregate_kinetic_eq_sum (u : ι→PhysSpace→E) (hu : ∀ i,ContDiff ℝ 1 (u i))
    (hc : ∀ i,HasCompactSupport (u i)) :
    aggregateKinetic u = ∑ i,∫ x,physicalCoordinateKinetic (u i) x := by
  unfold aggregateKinetic aggregateKineticDensity
  exact integral_finset_sum _ fun i _ => actual_coordinate_kinetic_integrable _ (hu i) (hc i)

theorem aggregate_mixed_integrable {n : ℕ} (a : Fin n→PhysSpace) (s : Fin n→ℝ)
    (hs : ∀ i,0<s i) (u : ι→PhysSpace→E) (hu : ∀ i,Continuous (u i))
    (hc : ∀ i,HasCompactSupport (u i)) :
    Integrable (fun x => actualVoronoiWeight a s x*aggregateMass u x) volume := by
  simp_rw [aggregateMass,Finset.mul_sum]
  exact integrable_finset_sum _ fun i _ => physical_voronoi_mixed_integrable a s hs (u i) (hu i) (hc i)

theorem aggregate_mixed_eq_sum {n : ℕ} (a : Fin n→PhysSpace) (s : Fin n→ℝ)
    (hs : ∀ i,0<s i) (u : ι→PhysSpace→E) (hu : ∀ i,Continuous (u i))
    (hc : ∀ i,HasCompactSupport (u i)) :
    (∫ x,actualVoronoiWeight a s x*aggregateMass u x) =
      ∑ i,∫ x,actualVoronoiWeight a s x*physicalMassDensity (u i) x := by
  simp_rw [aggregateMass,Finset.mul_sum]
  exact integral_finset_sum _ fun i _ => physical_voronoi_mixed_integrable a s hs (u i) (hu i) (hc i)

theorem aggregate_nearest_integrable {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n→PhysSpace) (ha : Function.Injective a) (u : ι→PhysSpace→E)
    (hu : ∀ i,ContDiff ℝ 1 (u i)) (hc : ∀ i,HasCompactSupport (u i)) :
    Integrable (fun x => nearestAnchorWeight a x*aggregateMass u x) volume := by
  simp_rw [aggregateMass,Finset.mul_sum]
  exact integrable_finset_sum _ fun i _ =>
    (physical_nearest_integrated_localization a ha (u i) (hu i) (hc i) 4
      (by norm_num) actual_oneCenterHardy_four).1

theorem aggregate_nearest_eq_sum {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n→PhysSpace) (ha : Function.Injective a) (u : ι→PhysSpace→E)
    (hu : ∀ i,ContDiff ℝ 1 (u i)) (hc : ∀ i,HasCompactSupport (u i)) :
    (∫ x,nearestAnchorWeight a x*aggregateMass u x) =
      ∑ i,∫ x,nearestAnchorWeight a x*physicalMassDensity (u i) x := by
  simp_rw [aggregateMass,Finset.mul_sum]
  exact integral_finset_sum _ fun i _ =>
    (physical_nearest_integrated_localization a ha (u i) (hu i) (hc i) 4
      (by norm_num) actual_oneCenterHardy_four).1

theorem aggregate_half_kinetic_cutoff {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n→PhysSpace) (ha : Function.Injective a) (u : ι→PhysSpace→E)
    (hu : ∀ i,ContDiff ℝ 1 (u i)) (hc : ∀ i,HasCompactSupport (u i))
    (b : ℝ) (hb : 0≤b) (hbSmall : b≤1/64) :
    (1/2:ℝ)*aggregateKinetic u-516*b*(∫ x,actualVoronoiWeight a (anchorScale a) x*aggregateMass u x) ≤
      aggregateKinetic u-b*(∫ x,nearestAnchorWeight a x*aggregateMass u x) := by
  have hcut (i : ι) := physical_nearest_Hardy_cutoff a ha (u i) (hu i) (hc i) 4 b
    (∫ x,physicalCoordinateKinetic (u i) x) (by norm_num) hb (by norm_num;exact hbSmall)
    actual_oneCenterHardy_four (actual_integrated_kinetic_domination _ (hu i) (hc i))
  have hsum := Finset.sum_le_sum (fun i (_:i ∈ (Finset.univ : Finset ι)) => hcut i)
  simp only [show (128:ℝ)*4+4=516 by norm_num] at hsum
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at hsum
  rw [aggregate_kinetic_eq_sum u hu hc,
    aggregate_mixed_eq_sum a (anchorScale a)
      (fun i => div_pos (nearestSeparation_pos a ha i) (by norm_num)) u
      (fun i => (hu i).continuous) hc,aggregate_nearest_eq_sum a ha u hu hc]
  exact hsum

/-- One kinetic LT inequality on the TOTAL physical conditional
density gives the sharp spin dependence q of the aggregate
probe penalty. There is no individual LT hypothesis. -/
theorem aggregate_probe_bound_from_LT {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n→PhysSpace) (ha : Function.Injective a) (u : ι→PhysSpace→E)
    (hu : ∀ i,ContDiff ℝ 1 (u i)) (hc : ∀ i,HasCompactSupport (u i))
    (K q b : ℝ) (hK : 0<K) (hq : 0<q) (hb : 0≤b) (hbSmall : b≤1/64)
    (hLT : (K/q^(2/3:ℝ))*(∫ x,aggregateMass u x^(5/3:ℝ)) ≤ aggregateKinetic u) :
    b*(∫ x,nearestAnchorWeight a x*aggregateMass u x) -
      (conditionalCapConstant K 516*physicalCapConstant)*q*b^(5/2:ℝ)*
        (∑ i,(nearestSeparation a i)⁻¹^2) ≤ aggregateKinetic u := by
  exact actual_conditional_probe_from_voronoi_and_LT a ha (aggregateMass u)
    K q 516 b (aggregateKinetic u) _ hK hq (by norm_num) hb
    (aggregate_mass_nonneg u) (aggregate_mass_LiebThirring_integrable u (fun i => (hu i).continuous) hc)
    (aggregate_mixed_integrable a (anchorScale a)
      (fun i => div_pos (nearestSeparation_pos a ha i) (by norm_num)) u
      (fun i => (hu i).continuous) hc)
    (aggregate_half_kinetic_cutoff a ha u hu hc b hb hbSmall) hLT

/-- Singleton anchor: no anchor-anchor penalty (and no LT needed),
the actual aggregate one-centre Hardy estimate comes from R9. -/
theorem aggregate_single_anchor_Hardy (a : PhysSpace) (u : ι→PhysSpace→E)
    (hu : ∀ i,ContDiff ℝ 1 (u i)) (hc : ∀ i,HasCompactSupport (u i)) (b : ℝ)
    (hb : 0≤b) (hbSmall : b≤1/4) :
    Integrable (fun x => (dist x a)⁻¹^2*aggregateMass u x) volume ∧
    b*(∫ x,(dist x a)⁻¹^2*aggregateMass u x) ≤ aggregateKinetic u := by
  have h (i : ι) := actual_oneCenterHardy_four a (u i) (hu i) (hc i)
  have hi : Integrable (fun x => (dist x a)⁻¹^2*aggregateMass u x) volume := by
    simp_rw [aggregateMass,Finset.mul_sum]
    exact integrable_finset_sum _ fun i _ => (h i).1
  refine ⟨hi,?_⟩
  have hbound (i : ι) : (∫ x,(dist x a)⁻¹^2*physicalMassDensity (u i) x) ≤
      4*(∫ x,physicalCoordinateKinetic (u i) x) :=
    (h i).2.trans (mul_le_mul_of_nonneg_left (actual_integrated_kinetic_domination _ (hu i) (hc i)) (by norm_num))
  have hs := Finset.sum_le_sum (fun i (_:i ∈ (Finset.univ : Finset ι)) => hbound i)
  rw [←Finset.mul_sum,←aggregate_kinetic_eq_sum u hu hc] at hs
  simp_rw [aggregateMass,Finset.mul_sum,integral_finset_sum _ (fun i _ => (h i).1)]
  have hm := mul_le_mul_of_nonneg_left hs hb
  have ht := mul_le_mul_of_nonneg_right hbSmall (aggregate_kinetic_nonneg u)
  linarith
end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.aggregate_mass_compactSupport
#print axioms NeutralFrohlichGram.aggregate_mass_LiebThirring_integrable
#print axioms NeutralFrohlichGram.aggregate_kinetic_eq_sum
#print axioms NeutralFrohlichGram.aggregate_mixed_eq_sum
#print axioms NeutralFrohlichGram.aggregate_nearest_integrable
#print axioms NeutralFrohlichGram.aggregate_nearest_eq_sum
#print axioms NeutralFrohlichGram.aggregate_half_kinetic_cutoff
#print axioms NeutralFrohlichGram.aggregate_probe_bound_from_LT
#print axioms NeutralFrohlichGram.aggregate_single_anchor_Hardy
