import SteklovActualFrontierFinite
import SteklovActualThinMaxArea
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
A physical finite-rank bridge from the classical Steklov
orthogonal-complement inequality to the exact negative-index cap used
by the manuscript's thin upper bound and rigidity. The moments are
literal L² pairings on the actual Euclidean body frontier. No eigenbasis
or classical Steklov operator library is constructed here: the lower
complement inequality, at the requested spectral threshold, is named
explicitly.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology NNReal
namespace SharpSteklov
namespace DiameterAlignedBody

variable (K : DiameterAlignedBody)

def actualBoundaryTracePair (u φ : Plane → ℝ) : ℝ :=
  ∫ z in frontier K.carrier, u z*φ z ∂Measure.hausdorffMeasure 1

private theorem actualTrace_memLp_of_LipschitzOn {u : Plane → ℝ} {L : ℝ≥0}
    (hu : LipschitzOnWith L u K.carrier) :
    MemLp u 2 ((Measure.hausdorffMeasure (X := Plane) 1).restrict (frontier K.carrier)) := by
  let μ := (Measure.hausdorffMeasure (X := Plane) 1).restrict (frontier K.carrier)
  letI : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact K.actual_frontier_hausdorff_measure_finite⟩
  have hFront : frontier K.carrier ⊆ K.carrier := by
    intro z hz
    have h := frontier_subset_closure hz
    rwa [K.compact.isClosed.closure_eq] at h
  obtain ⟨F,hLip,hEq⟩ := hu.extend_real
  obtain ⟨M,hM⟩ := (K.compact.image hLip.continuous).isBounded.exists_norm_le
  have hAE : F =ᵐ[μ] u := by
    filter_upwards [ae_restrict_mem (μ := Measure.hausdorffMeasure (X := Plane) 1)
      (isClosed_frontier.measurableSet : MeasurableSet (frontier K.carrier))] with z hz
    exact (hEq (hFront hz)).symm
  have hF : MemLp F 2 μ := by
    apply MemLp.of_bound hLip.continuous.aestronglyMeasurable M
    filter_upwards [ae_restrict_mem (μ := Measure.hausdorffMeasure (X := Plane) 1)
      (isClosed_frontier.measurableSet : MeasurableSet (frontier K.carrier))] with z hz
    exact hM _ (mem_image_of_mem F (hFront hz))
  exact (memLp_congr_ae hAE).1 hF

/-- Classical lower complement at t: for n actual boundary functions in
L²(arclength), zero true boundary moments imply nonnegative true physical
energy minus t times the true squared boundary trace. For Steklov
eigenfunctions this is the usual lower complement inequality at the nth
eigenvalue. -/
def ActualSteklovLowerComplement (t : ℝ) (n : ℕ) : Prop :=
  ∃ φ : Fin n → Plane → ℝ,
    (∀ i, MemLp (φ i) 2 ((Measure.hausdorffMeasure (X := Plane) 1).restrict (frontier K.carrier))) ∧
    ∀ u : Plane → ℝ, EuclideanWeakH1 (interior K.carrier) u →
      (∃ L,LipschitzOnWith L u K.carrier) →
      (∀ i, K.actualBoundaryTracePair u (φ i) = 0) →
      0 ≤ K.actualSteklovProbeForm t u

theorem actual_trial_index_cap_of_classical_complement {t : ℝ} {n : ℕ}
    (hSpec : K.ActualSteklovLowerComplement t n) : K.ActualTrialIndexCap t n := by
  obtain ⟨φ,hφ,hLower⟩ := hSpec
  intro V hFin hAdmiss hNeg _
  letI : FiniteDimensional ℝ V := hFin
  let μ := (Measure.hausdorffMeasure (X := Plane) 1).restrict (frontier K.carrier)
  have hPair (i : Fin n) (u : V) : Integrable (fun z => (u : Plane → ℝ) z*φ i z) μ := by
    obtain ⟨L,hL⟩ := (hAdmiss (u : Plane → ℝ) u.property).2
    exact (K.actualTrace_memLp_of_LipschitzOn hL).integrable_mul (hφ i)
  let F : V →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun u i => K.actualBoundaryTracePair u (φ i)
      map_add' := by
        intro u v
        funext i
        change (∫ z, (((u : Plane → ℝ) z)+((v : Plane → ℝ) z))*φ i z ∂μ) =
          (∫ z, (u : Plane → ℝ) z*φ i z ∂μ)+(∫ z, (v : Plane → ℝ) z*φ i z ∂μ)
        simp only [add_mul]
        exact integral_add (hPair i u) (hPair i v)
      map_smul' := by
        intro c u
        funext i
        change (∫ z, (c*((u : Plane → ℝ) z))*φ i z ∂μ) =
          c * (∫ z, (u : Plane → ℝ) z*φ i z ∂μ)
        simp only [mul_assoc]
        exact integral_const_mul c _ }
  have hKer (u : V) (hMu : F u=0) : u=0 := by
    by_contra hu
    have hu' : (u : Plane → ℝ) ≠ 0 := fun h => hu (Subtype.ext h)
    have hMom (i : Fin n) : K.actualBoundaryTracePair u (φ i) = 0 := congrFun hMu i
    have h0 := hLower u (hAdmiss u u.property).1 (hAdmiss u u.property).2 hMom
    exact (not_le_of_gt (hNeg u u.property hu')) h0
  have hInj : Function.Injective F := by
    intro u v h
    apply sub_eq_zero.mp
    apply hKer
    rw [map_sub,h,sub_self]
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hInj

theorem actual_thin_convex_upper_slope_of_classical_complement
    (K : ℕ → DiameterAlignedBody) (t : ℕ → ℝ)
    (hT : ∀ n, 0 < t n)
    (hSpec : ∀ n, (K n).ActualSteklovLowerComplement (t n) n)
    (hWidth : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop,
      ∀ x ∈ Icc (0 : ℝ) 1, (K n).width x ≤ d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, t n ≤ (Real.pi/stripAlpha+δ)*(n : ℝ) :=
  actual_thin_convex_upper_slope_of_index_cap K t hT
    (fun n => (K n).actual_trial_index_cap_of_classical_complement (hSpec n)) hWidth hδ


theorem actual_thin_convex_literally_scaled_geometry_of_classical_complement
    (K : ℕ → DiameterAlignedBody) (t : ℕ → ℝ)
    (hT : ∀ n, 0 < t n)
    (hSpec : ∀ n, (K n).ActualSteklovLowerComplement (t n) n)
    (hWidth : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop,
      ∀ x ∈ Icc (0 : ℝ) 1, (K n).width x ≤ d)
    (hRate : Tendsto (fun n : ℕ => t n/(n : ℝ)) atTop (𝓝 (Real.pi/stripAlpha))) :
    (∀ e : ℝ, 0 < e → e < 1/2 → ∀ d : ℝ, 0 < d →
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc e (1-e), |(n : ℝ)*(K n).width x-2*stripAlpha/Real.pi| < d) ∧
    Tendsto (fun n : ℕ => (n : ℝ)*(K n).actualMaximumWidth) atTop (𝓝 (2*stripAlpha/Real.pi)) ∧
    Tendsto (fun n : ℕ => (n : ℝ)*((volume : Measure Plane) (K n).carrier).toReal)
      atTop (𝓝 (2*stripAlpha/Real.pi)) :=
  actual_thin_convex_literally_scaled_geometry_of_index_cap K t hT
    (fun n => (K n).actual_trial_index_cap_of_classical_complement (hSpec n)) hWidth hRate

#print axioms actual_trial_index_cap_of_classical_complement
#print axioms actual_thin_convex_upper_slope_of_classical_complement
#print axioms actual_thin_convex_literally_scaled_geometry_of_classical_complement

end DiameterAlignedBody
end SharpSteklov
