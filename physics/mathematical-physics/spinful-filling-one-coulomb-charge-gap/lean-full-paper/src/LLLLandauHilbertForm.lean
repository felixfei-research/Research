import LLLLandauDenseForm
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 800000

abbrev LandauJetHilbert (L : ℝ) := WithLp 2 (LandauL2 L × LandauL2 L)
abbrev LandauHilbertAmbient (L : ℝ) := WithLp 2 (LandauL2 L × LandauJetHilbert L)

def landauHilbertEquiv (L : ℝ) : LandauHilbertAmbient L ≃L[ℂ] LandauAmbient L :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (LandauL2 L) (LandauJetHilbert L)).trans
    ((ContinuousLinearEquiv.refl ℂ (LandauL2 L)).prodCongr
      (WithLp.prodContinuousLinearEquiv 2 ℂ (LandauL2 L) (LandauL2 L)))

def landauFormSpace (L : ℝ) : Submodule ℂ (LandauHilbertAmbient L) :=
  (landauH1Submodule L).comap (landauHilbertEquiv L).toLinearEquiv.toLinearMap

theorem landau_formSpace_closed (L : ℝ) : IsClosed (landauFormSpace L : Set (LandauHilbertAmbient L)) :=
  (Submodule.isClosed_topologicalClosure (landauCoreSubmodule L)).preimage (landauHilbertEquiv L).continuous

instance (L : ℝ) : CompleteSpace (landauFormSpace L) := (landau_formSpace_closed L).completeSpace_coe

def landauFormClass {L : ℝ} (v : landauFormSpace L) : LandauAmbient L := landauHilbertEquiv L v.1

theorem landau_formClass_mem {L : ℝ} (v : landauFormSpace L) : landauFormClass v ∈ landauH1 L := v.2

def landauInclusion (L : ℝ) : landauFormSpace L →L[ℂ] LandauL2 L :=
  (ContinuousLinearMap.fst ℂ (LandauL2 L) (LandauL2 L × LandauL2 L)).comp
    ((landauHilbertEquiv L).toContinuousLinearMap.comp (landauFormSpace L).subtypeL)

theorem landau_inclusion_injective {L : ℝ} (hL : 0<L) :
    Function.Injective (landauInclusion L) := by
  intro x y h
  have E := landauH1_value_injective hL
    (a₁:=⟨landauFormClass x,landau_formClass_mem x⟩)
    (a₂:=⟨landauFormClass y,landau_formClass_mem y⟩) h
  apply Subtype.ext
  exact (landauHilbertEquiv L).injective (congrArg Subtype.val E)

theorem landau_inclusion_dense {L : ℝ} {M : ℕ} (hL : 0<L) (harea : L^2=2*Real.pi*(M:ℝ)) :
    DenseRange (landauInclusion L) := by
  have E : Set.range (landauInclusion L) = Set.range (landauH1Value L) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨⟨landauFormClass z,landau_formClass_mem z⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      have hz : (landauHilbertEquiv L).symm z.1 ∈ landauFormSpace L := by
        change landauHilbertEquiv L ((landauHilbertEquiv L).symm z.1) ∈ landauH1Submodule L
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact z.2
      refine ⟨⟨_,hz⟩,?_⟩
      change (landauHilbertEquiv L ((landauHilbertEquiv L).symm z.1)).1 = z.1.1
      rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [denseRange_iff_closure_range,E,← denseRange_iff_closure_range]
  exact landauH1_value_dense hL harea

def landauFormEnergy {L : ℝ} (v w : landauFormSpace L) : ℂ :=
  ⟪(landauFormClass v).2.1,(landauFormClass w).2.1⟫_ℂ +
  ⟪(landauFormClass v).2.2,(landauFormClass w).2.2⟫_ℂ

theorem landau_form_inner {L : ℝ} (v w : landauFormSpace L) :
    ⟪v,w⟫_ℂ = ⟪landauInclusion L v,landauInclusion L w⟫_ℂ+landauFormEnergy v w := by
  rfl

theorem landau_form_energy_self {L : ℝ} (v : landauFormSpace L) :
    (landauFormEnergy v v).re=landauGraphEnergy (landauFormClass v) := by
  unfold landauFormEnergy landauGraphEnergy
  rw [Complex.add_re,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  simp [pow_two,Complex.mul_re]

theorem landau_form_ground_bound {L : ℝ} (hL : 0≤L) (v : landauFormSpace L) :
    ‖landauInclusion L v‖^2≤(landauFormEnergy v v).re := by
  rw [landau_form_energy_self]
  have H := landau_graph_form_all hL (landau_formClass_mem v)
  change ‖landauGraphFirst (landauFormClass v)‖^2 =
    landauGraphEnergy (landauFormClass v) - ‖landauInclusion L v‖^2 at H
  linarith [sq_nonneg ‖landauGraphFirst (landauFormClass v)‖]

#print axioms landau_formSpace_closed
#print axioms landau_inclusion_dense
#print axioms landau_form_ground_bound
end
end LLLCharge
