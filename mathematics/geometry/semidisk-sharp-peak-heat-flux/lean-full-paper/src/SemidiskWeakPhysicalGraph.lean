import SemidiskActualRellich
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

def axis (i : Fin 2) : Point := if i=0 then (1,0) else (0,1)

theorem physical_gradient_component_ae (u : GradGraph) (f : Point→ℝ)
    (h : (u.2 : Point→EuclideanSpace ℝ (Fin 2)) =ᵐ[(volume:Measure Point)] actualGradient f)
    (i : Fin 2) :
    (endoGradComponent i u.2 : Point→ℝ)=ᵐ[(volume:Measure Point)] (fun z=>fderiv ℝ f z (axis i)) := by
  filter_upwards [(EuclideanSpace.proj (𝕜:=ℝ) i).coeFn_compLpL u.2,h] with z hz he
  unfold endoGradComponent
  rw [hz,he]
  fin_cases i <;> rfl

def testMass (f : Point→ℝ) (hf:ContDiff ℝ ∞ f) (hc:HasCompactSupport f) : PlaneMass :=
  (hf.continuous.memLp_of_hasCompactSupport hc).toLp f

def testPartial (f : Point→ℝ) (hf:ContDiff ℝ ∞ f) (hc:HasCompactSupport f) (i : Fin 2) : PlaneMass :=
  ((endo_rect_actual_partial_cont (hf.of_le (by simp)) (axis i)).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ (axis i))).toLp
    (fun z=>fderiv ℝ f z (axis i))

def weakJetTest (φ : Point→ℝ) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) (i : Fin 2) :
    GradGraph→L[ℝ]ℝ :=
  ((innerSL ℝ (testPartial φ hφ hc i)).comp (ContinuousLinearMap.fst ℝ _ _))+
  ((innerSL ℝ (testMass φ hφ hc)).comp ((endoGradComponent i).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem weakJetTest_core {Ω : Set Point} (u : GradGraph) (hu:u∈physicalDirCore Ω)
    (φ : Point→ℝ) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) (i : Fin 2) :
    weakJetTest φ hφ hc i u=0 := by
  obtain ⟨f,hf,hK,hs,h0,h1⟩:=hu
  let v:=axis i
  let Df:= fun z=>fderiv ℝ f z v
  let Dφ:= fun z=>fderiv ℝ φ z v
  have hfD:Continuous Df := endo_rect_actual_partial_cont (hf.of_le (by simp)) v
  have hφD:Continuous Dφ := endo_rect_actual_partial_cont (hφ.of_le (by simp)) v
  have h1i:=physical_gradient_component_ae u f h1 i
  have hT := (Lp.memLp (testPartial φ hφ hc i)).coeFn_toLp
  have hφ0 : (testMass φ hφ hc : Point→ℝ)=ᵐ[(volume:Measure Point)] φ :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).coeFn_toLp
  have hφ1 : (testPartial φ hφ hc i : Point→ℝ)=ᵐ[(volume:Measure Point)] Dφ :=
    (hφD.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)).coeFn_toLp
  change ⟪testPartial φ hφ hc i,u.1⟫_ℝ+⟪testMass φ hφ hc,endoGradComponent i u.2⟫_ℝ=0
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  have he0 : (∫ z,⟪testPartial φ hφ hc i z,u.1 z⟫_ℝ)=∫ z,f z*Dφ z := by
    apply integral_congr_ae
    filter_upwards [h0,hφ1] with z hz hD
    rw [hz,hD]; rfl
  have he1 : (∫ z,⟪testMass φ hφ hc z,(endoGradComponent i u.2) z⟫_ℝ)=∫ z,Df z*φ z := by
    apply integral_congr_ae
    filter_upwards [h1i,hφ0] with z hz hP
    rw [hz,hP]; rfl
  rw [he0,he1]
  have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=(volume:Measure Point)) (f:=f) (g:=φ) (v:=v)
    ((hfD.mul hφ.continuous).integrable_of_hasCompactSupport ((hK.fderiv_apply ℝ v).mul_right))
    ((hf.continuous.mul hφD).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).mul_left))
    ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hK.mul_right)
    (hf.differentiable (by simp)) (hφ.differentiable (by simp))
  change (∫ z,f z*Dφ z)=-(∫ z,Df z*φ z) at H
  linarith

theorem weakJetTest_closed {Ω : Set Point} (u : GradGraph) (hu:u∈endoDirichletGraph Ω)
    (φ : Point→ℝ) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) (i : Fin 2) :
    weakJetTest φ hφ hc i u=0 := by
  let B := LinearMap.ker (weakJetTest φ hφ hc i).toLinearMap
  have hB:IsClosed (B:Set GradGraph) := ContinuousLinearMap.isClosed_ker (weakJetTest φ hφ hc i)
  exact (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (fun v hv=>weakJetTest_core v hv φ hφ hc i)) hB) hu

#print axioms weakJetTest_core
#print axioms weakJetTest_closed
end SemidiskPhysical
