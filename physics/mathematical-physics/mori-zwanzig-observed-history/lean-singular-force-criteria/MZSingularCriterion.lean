import MZSingularDyson
import MZSingularPivot

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZResidue
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem singular_initial_zero
    (B : H→L[ℂ] H) (w : ℝ→H) (g : H) (h : w 0=g) : singularForceCoordinate B w g 0=0 := by
  simp [singularForceCoordinate,primitive,h]

set_option maxHeartbeats 1200000 in
theorem singular_ordinary_force_criteria
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] [CompleteSpace K]
    (L : H →ₗ.[ℂ] H) (hL : L.IsClosed)
    (hPL : (MZRawDyson.observedOperator K L).IsClosable)
    (U : ℝ→H→L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ v, ‖U t v‖≤‖v‖) (hg : MZRawDyson.GeneratedBy L U)
    (hA : (MZYosida.rawCompression K L).IsClosable)
    (S : ℝ→K→L[ℂ] K) (hS : MZRawDyson.SemigroupOnPositive S)
    (hsg : MZRawDyson.GeneratedBy (MZYosida.rawCompression K L).closure S)
    (T : ℝ) (hT : 0<T) (g : K) :
    let B := singularEmbedding U hU hc
    let w := fun t=>(singularOrbit K S g t:H)
    let F := singularForceCoordinate B w (g:H)
    DenseRange B ∧ Function.Injective B ∧ F 0=0 ∧
    (∀ t y z, (y,z)∈L.adjoint.graph →
      inner ℂ (F t) (y-z)=inner ℂ (primitive w t) z-inner ℂ (w t-g) y) ∧
    (Nonempty (MZRaw.RawMotion K L.graph T (g:H)) ↔
      ∀ t∈Icc 0 T, F t∈range B) ∧
    (Nonempty (MZRawDyson.DysonMotion K L U T (g:H)) ↔
      ∃ h : ℝ→H, LocallyIntegrable h volume ∧ ∀ t∈Icc 0 T, B (primitive h t)=F t) := by
  intro B w F
  refine ⟨singular_extrapolation_dense_embedding L U hU hc hg,
    generatorLaplaceOne_injective U hU.1 hc hU.2.2 hU.2.1,?_,
    singular_extrapolation_on_original_adjoint_test L U hU hc hg w g,
    singular_raw_iff_force_in_original_space K L U hU hc hg hA S hS hsg T hT g,?_⟩
  · apply singular_initial_zero
    simp [w,singularOrbit,hS.2.1]
  · constructor
    · rintro ⟨M⟩
      let h := (Ioc 0 T).indicator M.h
      have hI : Integrable h volume := (integrable_indicator_iff measurableSet_Ioc).mpr M.integrable_h
      have he : h=ᵐ[volume.restrict (Ioc 0 T)] M.h := indicator_ae_eq_restrict measurableSet_Ioc
      exact ⟨h,hI.locallyIntegrable,(singular_dyson_iff_force_primitive K L hL hPL U hU hc hg hA S hS hsg
        T hT g h hI.locallyIntegrable).mp ⟨M,he.symm⟩⟩
    · rintro ⟨h,hh,hF⟩
      obtain ⟨M,-⟩ := (singular_dyson_iff_force_primitive K L hL hPL U hU hc hg hA S hS hsg
        T hT g h hh).mpr hF
      exact ⟨M⟩

#print axioms singular_ordinary_force_criteria
end MZResidue
