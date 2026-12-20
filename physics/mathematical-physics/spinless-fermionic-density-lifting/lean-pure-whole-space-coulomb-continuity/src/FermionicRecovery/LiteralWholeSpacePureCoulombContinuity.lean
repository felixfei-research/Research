import FermionicRecovery.ActualCoulombH1Continuity
import FermionicRecovery.LiteralWholeSpaceFixedStatePureLift
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Literal whole-space 3D pure constrained search for repulsive Coulomb

The admissible class here is the exact spinless complex pure-search class for
fixed particle number at least two. The input sequence has genuine strong H¹
convergence of the density roots. This is not the general interaction-class,
Dirichlet, spinful or mixed-state version of the original conjecture.
-/
open MeasureTheory Set Filter Function
open scoped Topology ENNReal
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir

variable {n : ℕ}

private theorem from_literal_normalized_weak_pure
    (a : PhysicalPoint 2 → ℝ) (ψ : PhysicalConfig 2 (n+1) → ℂ)
    (q : PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ)
    (hψ : LiteralNormalizedWeakPureAt a ψ q) :
    LiteralWeakPhysicalCoulombState ψ q := by
  rcases hψ with ⟨hM,hL,hN,hA,hR,hq⟩
  exact ⟨hM,hL,hA,hq⟩

/-- Strong H¹ recovery of the same reference state, exact densities at every
original index, and actual kinetic-plus-repulsive-interaction cost convergence. -/
theorem literal_whole_space_spinless_pure_coulomb_energetic_recovery
    (F : LiteralRecoveryRootFamily 2 (n+1))
    (ψ : PhysicalConfig 2 (n+1) → ℂ)
    (q : PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ)
    (hψ : LiteralNormalizedWeakPureAt F.a ψ q) :
    ∃ U : ℕ → PhysicalConfig 2 (n+1) → ℂ,
    ∃ g : ℕ → PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ,
      (∀ k, ExactPureCompetitor (literalWholeCoulombInteraction (n := n)) (F.b k) (U k) (g k)) ∧
      Tendsto (fun k => actualPureH1DiffSq (U k) ψ (g k) q) atTop (𝓝 0) ∧
      Tendsto (fun k => actualPureCost (literalWholeCoulombInteraction (n := n)) (U k) (g k)) atTop
        (𝓝 (actualPureCost (literalWholeCoulombInteraction (n := n)) ψ q)) := by
  obtain ⟨U,g,hU,hH⟩ := literal_whole_space_spinless_fixed_state_pure_H1_lift F ψ q hψ
  have hWeak (k : ℕ) : LiteralWeakPhysicalCoulombState (U k) (g k) :=
    from_literal_normalized_weak_pure (F.b k) (U k) (g k) (hU k)
  have hRef := from_literal_normalized_weak_pure F.a ψ q hψ
  refine ⟨U,g,?_,hH,literal_coulomb_total_cost_continuous_under_actual_H1 U ψ g q hWeak hRef hH⟩
  intro k
  rcases hU k with ⟨hM,hL,hN,hA,hR,hq⟩
  exact ⟨hM,hL,hN,hA,hR,literal_weak_physical_coulomb_probability_integrable _ _ (hWeak k),hq⟩

/-- The upper bound compares with every true pure reference competitor; it
neither assumes an infimum attainer nor puts recovery in its hypotheses. -/
theorem literal_pure_LevyLieb_whole_space_3D_coulomb_limsup
    (F : LiteralRecoveryRootFamily 2 (n+1)) :
    limsup (fun k => exactPureConstrainedSearch (literalWholeCoulombInteraction (n := n)) (F.b k)) atTop ≤
      exactPureConstrainedSearch (literalWholeCoulombInteraction (n := n)) F.a := by
  apply le_sInf
  intro E hE
  obtain ⟨ψ,q,hψ,rfl⟩ := hE
  have hAt : LiteralNormalizedWeakPureAt F.a ψ q :=
    ⟨hψ.measurable_state,hψ.square_integrable,hψ.normalized,hψ.antisymmetric,hψ.exact_density,
      hψ.weak_derivatives⟩
  obtain ⟨U,g,hU,_,hC⟩ := literal_whole_space_spinless_pure_coulomb_energetic_recovery F ψ q hAt
  have hUpper (k : ℕ) : exactPureConstrainedSearch (literalWholeCoulombInteraction (n := n)) (F.b k) ≤
      ENNReal.ofReal (actualPureCost (literalWholeCoulombInteraction (n := n)) (U k) (g k)) :=
    sInf_le ⟨U k,g k,hU k,rfl⟩
  have hCT : Tendsto
      (fun k => ENNReal.ofReal (actualPureCost (literalWholeCoulombInteraction (n := n)) (U k) (g k))) atTop
      (𝓝 (ENNReal.ofReal (actualPureCost (literalWholeCoulombInteraction (n := n)) ψ q))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hC
  have hEventually : ∀ᶠ k in (atTop : Filter ℕ),
      exactPureConstrainedSearch (literalWholeCoulombInteraction (n := n)) (F.b k) ≤
        ENNReal.ofReal (actualPureCost (literalWholeCoulombInteraction (n := n)) (U k) (g k)) :=
    Eventually.of_forall hUpper
  exact (limsup_le_limsup hEventually
    (by exact ⟨⊥,fun _ _ => bot_le⟩)
    (by exact ⟨⊤,Eventually.of_forall (fun _ => le_top)⟩)).trans_eq hCT.limsup_eq

/-- Both extrema refer to the very same already defined search and actual
repulsive potential. This continuity conclusion uses the independently
separated lower theorem rather than changing the functional. -/
theorem literal_pure_LevyLieb_whole_space_3D_coulomb_continuous
    (F : LiteralRecoveryRootFamily 2 (n+1)) :
    Tendsto (fun k => exactPureConstrainedSearch (literalWholeCoulombInteraction (n := n)) (F.b k)) atTop
      (𝓝 (exactPureConstrainedSearch (literalWholeCoulombInteraction (n := n)) F.a)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    (by exact ⟨⊤,Eventually.of_forall (fun _ => le_top)⟩)
    (by exact ⟨⊥,Eventually.of_forall (fun _ => bot_le)⟩)
  · exact literal_pure_LevyLieb_whole_space_liminf (n := n+1) literalCoulombKernel
      literalCoulombKernel_measurable literalCoulombKernel_nonneg
      F.b F.a F.bM F.aM F.b₂ F.a₂ F.m F.L
  · exact literal_pure_LevyLieb_whole_space_3D_coulomb_limsup F

end FermionicRecovery
