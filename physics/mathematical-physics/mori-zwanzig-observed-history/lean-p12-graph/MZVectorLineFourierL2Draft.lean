import MZVectorSchwartzDenseDraft
import MZVectorSchwartzIsometryDraft
import Mathlib.Analysis.Normed.Operator.Completeness

open Set MeasureTheory
open scoped SchwartzMap ENNReal
noncomputable section
namespace MZVectorLine
variable {I : Type*} [Fintype I]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => LineL2 E

def schwartzInclusion : 𝓢(ℝ,E) →L[ℂ] L2 :=
  SchwartzMap.toLpCLM ℂ E 2 volume

theorem schwartzInclusion_inj : Function.Injective (schwartzInclusion (I:=I)) :=
  SchwartzMap.injective_toLp 2 volume

def core : Submodule ℂ L2 := LinearMap.range (schwartzInclusion (I:=I)).toLinearMap
abbrev Core := ↥(core (I:=I))

def coreIncl : (Core (I:=I)) →L[ℂ] L2 :=
  ⟨(core (I:=I)).subtype,continuous_subtype_val⟩

theorem coreIncl_isometry : Isometry (coreIncl (I:=I)) := isometry_subtype_coe

theorem coreIncl_dense : DenseRange (coreIncl (I:=I)) := by
  refine (@schwartz_toLp_dense E _ _ _).mono ?_
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨f.toLp 2 volume,f,rfl⟩,rfl⟩

def spaceToCore : 𝓢(ℝ,E) ≃ₗ[ℂ] (Core (I:=I)) :=
  LinearEquiv.ofInjective (schwartzInclusion (I:=I)).toLinearMap schwartzInclusion_inj

theorem spaceToCore_val (f : 𝓢(ℝ,E)) :
    (coreIncl (I:=I)) ((spaceToCore (I:=I)) f) = f.toLp 2 volume := rfl

def coreFourierLinear : (Core (I:=I)) →ₗ[ℂ] L2 :=
  (schwartzInclusion (I:=I)).toLinearMap.comp ((SchwartzMap.fourierTransformCLM ℂ).toLinearMap.comp
    (spaceToCore (I:=I)).symm.toLinearMap)

theorem coreFourier_norm (x : (Core (I:=I))) : ‖(coreFourierLinear (I:=I)) x‖=‖x‖ := by
  obtain ⟨f,rfl⟩ := (spaceToCore (I:=I)).surjective x
  change ‖(schwartzInclusion (I:=I)) (SchwartzMap.fourierTransformCLM ℂ ((spaceToCore (I:=I)).symm ((spaceToCore (I:=I)) f)))‖=_
  rw [(spaceToCore (I:=I)).symm_apply_apply]
  exact schwartz_L2_norm f

def coreFourier : (Core (I:=I)) →L[ℂ] L2 :=
  (coreFourierLinear (I:=I)).mkContinuous 1 fun x => by rw [coreFourier_norm,one_mul]

def FourierL2CLM : L2 →L[ℂ] L2 :=
  (coreFourier (I:=I)).extend (coreIncl (I:=I)) (coreIncl_dense (I:=I)) coreIncl_isometry.isUniformInducing

@[simp] theorem FourierL2_on_schwartz (f : 𝓢(ℝ,E)) :
    (FourierL2CLM (I:=I)) (f.toLp 2 volume) = (SchwartzMap.fourierTransformCLM ℂ f).toLp 2 volume := by
  rw [← spaceToCore_val f]
  unfold FourierL2CLM
  rw [ContinuousLinearMap.extend_eq]
  change (schwartzInclusion (I:=I)) (SchwartzMap.fourierTransformCLM ℂ ((spaceToCore (I:=I)).symm ((spaceToCore (I:=I)) f)))=_
  rw [(spaceToCore (I:=I)).symm_apply_apply]
  rfl

theorem FourierL2CLM_norm (x : L2) : ‖(FourierL2CLM (I:=I)) x‖ = ‖x‖ := by
  refine (coreIncl_dense (I:=I)).induction_on x (isClosed_eq (FourierL2CLM (I:=I)).continuous.norm continuous_norm) ?_
  intro y
  unfold FourierL2CLM
  rw [ContinuousLinearMap.extend_eq]
  exact coreFourier_norm y

def FourierL2LI : L2 →ₗᵢ[ℂ] L2 :=
  ⟨(FourierL2CLM (I:=I)).toLinearMap,FourierL2CLM_norm⟩

theorem FourierL2LI_surj : Function.Surjective (FourierL2LI (I:=I)) := by
  have hc : IsClosed (Set.range (FourierL2LI (I:=I))) := (FourierL2LI (I:=I)).isometry.isClosedEmbedding.isClosed_range
  have hd : Dense (Set.range (FourierL2LI (I:=I))) := by
    refine (@schwartz_toLp_dense E _ _ _).mono ?_
    rintro _ ⟨f,rfl⟩
    obtain ⟨g,hg⟩ := (SchwartzMap.fourierTransformCLE ℂ).surjective f
    refine ⟨g.toLp 2 volume,?_⟩
    change (FourierL2CLM (I:=I)) (g.toLp 2 volume) = f.toLp 2 volume
    rw [FourierL2_on_schwartz]
    exact congrArg (fun k : 𝓢(ℝ,E) => k.toLp 2 volume) hg
  intro x
  simpa [hc.closure_eq] using hd x

/-- Continuous Fourier transform as a genuine norm-preserving equivalence on the real line. -/
def FourierL2 : L2 ≃ₗᵢ[ℂ] L2 :=
  LinearIsometryEquiv.ofSurjective (FourierL2LI (I:=I)) (FourierL2LI_surj (I:=I))

@[simp] theorem FourierL2_apply_test (f : 𝓢(ℝ,E)) :
    (FourierL2 (I:=I)) (f.toLp 2 volume) = (SchwartzMap.fourierTransformCLM ℂ f).toLp 2 volume :=
  FourierL2_on_schwartz f

#print axioms FourierL2
#print axioms FourierL2_apply_test
end MZVectorLine
