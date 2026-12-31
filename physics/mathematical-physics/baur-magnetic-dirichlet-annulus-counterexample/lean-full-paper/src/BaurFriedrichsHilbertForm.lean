import BaurPhysicalStateSpace
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace BaurAnnulus
set_option maxHeartbeats 1200000

abbrev BaurHilbertJet := WithLp 2 (BaurPlaneL2×BaurPlaneL2)
abbrev BaurHilbertAmbient := WithLp 2 (BaurPlaneL2×BaurHilbertJet)

def baurHilbertEquiv : BaurHilbertAmbient≃L[ℂ] BaurPlaneAmbient :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ BaurPlaneL2 BaurHilbertJet).trans
    ((ContinuousLinearEquiv.refl ℂ BaurPlaneL2).prodCongr (WithLp.prodContinuousLinearEquiv 2 ℂ BaurPlaneL2 BaurPlaneL2))

def baurFormSpace (B:ℝ) (Ω:Set ℂ):Submodule ℂ BaurHilbertAmbient :=
  (baurMagH10Submodule B Ω).comap baurHilbertEquiv.toLinearEquiv.toLinearMap

theorem baur_formSpace_closed (B:ℝ) (Ω:Set ℂ):IsClosed (baurFormSpace B Ω:Set BaurHilbertAmbient) :=
  (Submodule.isClosed_topologicalClosure (baurMagCoreSubmodule B Ω)).preimage baurHilbertEquiv.continuous

instance (B:ℝ) (Ω:Set ℂ):CompleteSpace (baurFormSpace B Ω):=(baur_formSpace_closed B Ω).completeSpace_coe

def baurFormClass {B:ℝ} {Ω:Set ℂ} (z:baurFormSpace B Ω):BaurPlaneAmbient:=baurHilbertEquiv z.val

theorem baur_form_class_mem {B:ℝ} {Ω:Set ℂ} (z:baurFormSpace B Ω):
    baurFormClass z∈baurMagH10 B Ω:=z.property

def baurFormToGraph (B:ℝ) (Ω:Set ℂ):baurFormSpace B Ω→L[ℂ] baurMagH10Submodule B Ω :=
  (baurHilbertEquiv.toContinuousLinearMap.comp (baurFormSpace B Ω).subtypeL).codRestrict
    (baurMagH10Submodule B Ω) baur_form_class_mem

def baurFormInclusion (B:ℝ) {Ω:Set ℂ} (hΩ:MeasurableSet Ω):
    baurFormSpace B Ω→L[ℂ] baurPhysicalState Ω :=
  (baurMagStateValue B hΩ).comp (baurFormToGraph B Ω)

theorem baur_form_to_graph_surjective (B:ℝ) (Ω:Set ℂ):
    Function.Surjective (baurFormToGraph B Ω) := by
  intro z
  have hz:baurHilbertEquiv.symm z.val∈baurFormSpace B Ω := by
    change baurHilbertEquiv (baurHilbertEquiv.symm z.val)∈baurMagH10Submodule B Ω
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact z.property
  refine ⟨⟨_,hz⟩,Subtype.ext ?_⟩
  exact baurHilbertEquiv.apply_symm_apply z.val

theorem baur_form_to_graph_injective (B:ℝ) (Ω:Set ℂ):
    Function.Injective (baurFormToGraph B Ω) := by
  intro x y h
  apply Subtype.ext
  exact baurHilbertEquiv.injective (congrArg Subtype.val h)

theorem baur_form_inclusion_injective (B:ℝ) {Ω:Set ℂ} (hΩ:MeasurableSet Ω):
    Function.Injective (baurFormInclusion B hΩ) :=
  (baur_mag_state_value_injective B hΩ).comp (baur_form_to_graph_injective B Ω)

theorem baur_form_inclusion_dense (B:ℝ) {Ω:Set ℂ} (hΩ:IsOpen Ω):
    DenseRange (baurFormInclusion B hΩ.measurableSet) := by
  have hEq:Set.range (baurFormInclusion B hΩ.measurableSet)=Set.range (baurMagStateValue B hΩ.measurableSet) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩;exact ⟨baurFormToGraph B Ω z,rfl⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨w,hw⟩ := baur_form_to_graph_surjective B Ω z
      exact ⟨w,by change baurMagStateValue B hΩ.measurableSet (baurFormToGraph B Ω w)=_;rw [hw]⟩
  rw [denseRange_iff_closure_range,hEq,←denseRange_iff_closure_range]
  exact baur_mag_state_value_dense B hΩ

def baurFormEnergy {B:ℝ} {Ω:Set ℂ} (x y:baurFormSpace B Ω) : ℂ :=
  ⟪(baurFormClass x).2.1,(baurFormClass y).2.1⟫_ℂ+
  ⟪(baurFormClass x).2.2,(baurFormClass y).2.2⟫_ℂ

theorem baur_form_inner {B:ℝ} {Ω:Set ℂ} (hΩ:MeasurableSet Ω) (x y:baurFormSpace B Ω):
    ⟪x,y⟫_ℂ=⟪baurFormInclusion B hΩ x,baurFormInclusion B hΩ y⟫_ℂ+baurFormEnergy x y := rfl

theorem baur_form_energy_self {B:ℝ} {Ω:Set ℂ} (x:baurFormSpace B Ω):
    (baurFormEnergy x x).re=baurMagEnergy (baurFormClass x) := by
  unfold baurFormEnergy baurMagEnergy
  rw [Complex.add_re,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  simp [pow_two,Complex.mul_re]

theorem baur_form_norm_mass_energy {B:ℝ} {Ω:Set ℂ} (hΩ:MeasurableSet Ω) (x:baurFormSpace B Ω):
    ‖x‖^2=baurMagMass (baurFormClass x)+baurMagEnergy (baurFormClass x) := by
  have H:=congrArg Complex.re (baur_form_inner hΩ x x)
  rw [Complex.add_re,baur_form_energy_self] at H
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) x]
  rw [RCLike.re_to_complex]
  rw [H]
  have h := InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) (baurFormInclusion B hΩ x)
  rw [RCLike.re_to_complex] at h
  rw [←h]
  rfl

#print axioms baur_formSpace_closed
#print axioms baur_form_inclusion_injective
#print axioms baur_form_inclusion_dense
#print axioms baur_form_norm_mass_energy
end BaurAnnulus
