import GarrigueActualEuclideanChart
import FermionicCompactness.PureConstrainedLiminf
import LiebActualComplexSobolevGraph

set_option maxHeartbeats 1600000
noncomputable section
open scoped ENNReal ContDiff
open MeasureTheory Filter Set Topology
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ}
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Y" => PhysicalConfig d N
local notation "I" => (Fin (N+1)×Fin (d+1))

def physicalEuclideanMeasurableEquiv : X≃ᵐ Y := {
  toEquiv:=physicalEuclideanCLE.toEquiv
  measurable_toFun:=physicalEuclideanCLE.continuous.measurable
  measurable_invFun:=physicalEuclideanCLE.symm.continuous.measurable }

theorem physicalEuclideanCLE_symm_preserving :
    MeasurePreserving (physicalEuclideanCLE (N:=N) (d:=d)).symm volume volume :=
  physicalEuclideanCLE_preserving.symm physicalEuclideanMeasurableEquiv

theorem actual_distributional_real_component {z:ActualH1Ambient N d ℂ} {Ω:Set X}
    (hz:z∈actualH1ZeroSet Ω) (R:ℂ→L[ℝ] ℝ) (i:I) (φ:ActualScalarSmoothTest X) :
    (∫ x,fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2)*R (z.1 x))=
      -(∫ x,φ.value x*R (z.2 i x)) := by
  have h := actual_complex_H1_dirichlet_distributional (N:=N) (d:=d) (K:=ℂ) Ω z hz i φ
  let a (x:X):ℝ := fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2)
  have ha : MemLp a 2 volume := ((φ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (φ.compact.fderiv_apply ℝ _)
  have hφ : MemLp φ.value 2 volume := φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact
  have hI : Integrable (fun x:X=>a x • z.1 x) volume := by
    apply (ha.norm.integrable_mul (Lp.memLp z.1).norm).mono'
      (ha.aestronglyMeasurable.smul (Lp.memLp z.1).aestronglyMeasurable)
    exact Eventually.of_forall fun x=>by rw [norm_smul]; rfl
  have hJ : Integrable (fun x:X=>φ.value x • z.2 i x) volume := by
    apply (hφ.norm.integrable_mul (Lp.memLp (z.2 i)).norm).mono'
      (hφ.aestronglyMeasurable.smul (Lp.memLp (z.2 i)).aestronglyMeasurable)
    exact Eventually.of_forall fun x=>by rw [norm_smul]; rfl
  have hr:=congrArg R h
  rw [map_add,map_zero,←R.integral_comp_comm hI,←R.integral_comp_comm hJ] at hr
  simp only [map_smul,smul_eq_mul] at hr
  exact eq_neg_of_add_eq_zero_left hr

theorem physical_graph_weak_component {Ω:Set X} {z:ActualH1Ambient N d ℂ}
    (hz:z∈actualH1ZeroSet Ω) (R:ℂ→L[ℝ] ℝ) (i:I) :
    FermionicReservoir.IsWeakDirectionalDerivative (μ:=volume)
      (FermionicReservoir.latticeCoordinateDirection i.1 i.2)
      (fun y:Y=>R (z.1 (physicalEuclideanCLE.symm y)))
      (fun y:Y=>R (z.2 i (physicalEuclideanCLE.symm y))) := by
  intro φ hφ hc
  let T:=physicalEuclideanCLE (N:=N) (d:=d)
  let ψ : ActualScalarSmoothTest X := ⟨φ ∘ T,hφ.comp T.contDiff,hc.comp_isClosedEmbedding T.toHomeomorph.isClosedEmbedding⟩
  have hP x : fderiv ℝ ψ.value x (actualParticleCoordinateDirection i.1 i.2)=
      fderiv ℝ φ (T x) (FermionicReservoir.latticeCoordinateDirection i.1 i.2) := by
    unfold ψ
    change fderiv ℝ (φ ∘ T) x _=_
    rw [fderiv_comp x (hφ.differentiable (by simp)).differentiableAt T.differentiableAt,T.fderiv,
      ContinuousLinearMap.comp_apply]
    exact congrArg (fderiv ℝ φ (T x)) (physicalEuclideanCLE_direction i.1 i.2)
  have h := actual_distributional_real_component hz R i ψ
  simp_rw [hP] at h
  rw [←physicalEuclideanCLE_preserving.integral_comp T.toHomeomorph.measurableEmbedding
      (fun y:Y=>fderiv ℝ φ y (FermionicReservoir.latticeCoordinateDirection i.1 i.2)*R (z.1 (T.symm y))),
      ←physicalEuclideanCLE_preserving.integral_comp T.toHomeomorph.measurableEmbedding
      (fun y:Y=>φ y*R (z.2 i (T.symm y)))]
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

theorem physical_graph_weak_complex {Ω:Set X} {z:ActualH1Ambient N d ℂ}
    (hz:z∈actualH1ZeroSet Ω) (i:I) :
    complexPhysicalWeakDerivative i
      (fun y:Y=>z.1 (physicalEuclideanCLE.symm y))
      (fun y:Y=>z.2 i (physicalEuclideanCLE.symm y)) :=
  ⟨physical_graph_weak_component hz Complex.reCLM i,physical_graph_weak_component hz Complex.imCLM i⟩

#print axioms physicalEuclideanCLE_symm_preserving
#print axioms actual_distributional_real_component
#print axioms physical_graph_weak_component
#print axioms physical_graph_weak_complex
end GarrigueFull
