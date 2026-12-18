import MZBernsteinMatrixFlowDraft
import MZBernsteinWeightedGeneralDraft

open Set MeasureTheory
open scoped Interval Matrix Matrix.Norms.Elementwise Topology BigOperators ENNReal
namespace MZResidue.Bernstein
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 160000

open FiniteAuxiliary Weighted
variable {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]
local notation "Mat" => Matrix I I ℂ
local notation "E" => EuclideanSpace ℂ I
local notation "Op" => (E →L[ℂ] E)
local notation "asOp" => TimeJet.timeJetToOp

noncomputable def modelMatrixKernel (R : J → Mat) (ω : J→ℂ) (β : ℝ) (n : ℕ)
    (T : ℝ → Op) (t : ℝ) : Mat :=
  asMatrix (explicitBernsteinKernel (asOp ∘ R) ω β n T t)

theorem model_matrix_kernel_continuous (R : J → Mat) (ω : J→ℂ) (β : ℝ) (n : ℕ) (T : ℝ → Op) :
    Continuous (modelMatrixKernel R ω β n T) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  rw [show (fun t => modelMatrixKernel R ω β n T t i j) =
    (fun t => (explicitBernsteinKernel (asOp ∘ R) ω β n T t (EuclideanSpace.basisFun I ℂ j)) i)
      from funext (fun t => asMatrix_entry _ _ _)]
  let p : E →L[ℂ] ℂ := PiLp.proj (𝕜 := ℂ) (p := 2) (β := fun _ : I => ℂ) i
  change Continuous (fun t => p ((explicitBernsteinKernel (asOp ∘ R) ω β n T t)
    (EuclideanSpace.basisFun I ℂ j)))
  have hc : Continuous (explicitBernsteinKernel (asOp ∘ R) ω β n T) := by
    unfold explicitBernsteinKernel reducedKernel impulse
    fun_prop
  exact p.continuous.comp (hc.clm_apply continuous_const)

theorem flowMatrix_continuous {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [CompleteSpace W] [IsScalarTower ℝ ℂ W]
    (A : (E×W)→L[ℝ] (E×W)) (hA) :
    Continuous (flowMatrix A hA) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  let p : E →L[ℂ] ℂ := PiLp.proj (𝕜 := ℂ) (p := 2) (β := fun _ : I => ℂ) i
  simp only [flowMatrix,physicalMatrix_entry]
  change Continuous (fun t => p ((flow A t (EuclideanSpace.basisFun I ℂ j,0)).1))
  exact p.continuous.comp (continuous_fst.comp ((flow_continuous A).clm_apply continuous_const))

theorem matrix_ode_of_physical {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [CompleteSpace W] [IsScalarTower ℝ ℂ W]
    (A : (E × W) →L[ℝ] (E × W)) (hA : ∀ a : ℂ,∀ v,A (a • v)=a • A v)
    (D L : ℝ→Mat) (hL : Continuous L)
    (hD : ∀ v : E,∀ t≥0,HasDerivAt (fun s => (flow A s (v,0)).1)
      (asOp (D t) ((flow A t (v,0)).1)-
        ∫ s in 0..t,asOp (L (t-s)) ((flow A s (v,0)).1)) t) :
    ∀ t≥0,flowMatrixDeriv A hA t=(D t)*flowMatrix A hA t-forwardMatrix L (flowMatrix A hA) t := by
  intro t ht
  let X := flowMatrix A hA
  let X' := flowMatrixDeriv A hA
  apply (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)).injective
  apply ContinuousLinearMap.ext
  intro v
  change asOp (X' t) v = asOp (D t*X t-forwardMatrix L X t) v
  have hD₁ (s : ℝ) : asOp (X' s) v=(A (flow A s (v,0))).1 := physicalMatrix_toOp _ _ v
  have hR (s : ℝ) : asOp (X s) v=(flow A s (v,0)).1 := physicalMatrix_toOp _ _ v
  let Df := ContinuousLinearMap.fst ℝ E W
  have hRaw := (flow_derivative A t).clm_apply (hasDerivAt_const t (v,(0:W)))
  have hPhys := Df.hasFDerivAt.comp_hasDerivAt t (by
    simpa only [ContinuousLinearMap.mul_apply,map_zero,add_zero] using hRaw)
  have he := hPhys.unique (hD v t ht)
  change (A (flow A t (v,0))).1 = _ at he
  simp_rw [←hR] at he
  rw [←hD₁ t,←matrix_forward_action L X hL (flowMatrix_continuous A hA) t ht v] at he
  have hmul : asOp (D t*X t) v=asOp (D t) (asOp (X t) v) := by
    simp only [TimeJet.timeJetToOp_apply,map_mul,ContinuousLinearMap.mul_apply]
  rw [←hmul] at he
  simpa only [map_sub,ContinuousLinearMap.sub_apply] using he

theorem actual_matrix_model_ode (D : Mat) (R : J→Mat) (ω : J→ℂ) (β : ℝ) (n : ℕ)
    (T : ℝ → Op) :
    let A := modelGenerator (asOp D) (asOp ∘ R) ω β n T
    let hA := model_generator_complex (asOp D) (asOp ∘ R) ω β n T
    let X := flowMatrix A hA
    let X' := flowMatrixDeriv A hA
    ∀ t≥0,X' t = D*X t-forwardMatrix (modelMatrixKernel R ω β n T) X t := by
  intro A hA X X'
  let L := modelMatrixKernel R ω β n T
  apply matrix_ode_of_physical A hA (fun _ => D) L (model_matrix_kernel_continuous _ _ _ _ _)
  intro v t ht
  let R₀ : J → Op := asOp ∘ R
  let G := bernsteinHidden R₀ ω β n
  let P := bernsteinInput R₀ n
  let Q := bernsteinOutput R₀ n T
  obtain ⟨_,_,_,_,_,hModel⟩ := feedback_exact_memory ((asOp D).restrictScalars ℝ) G P Q v
  have hh := hModel t ht
  let Xv := fun s => (flow A s (v,0)).1
  change HasDerivAt Xv (asOp D (Xv t)-
    ∫ s in 0..t,memoryFeedbackKernel G P Q (t-s) (Xv s)) t at hh
  have hInt : (∫ s in 0..t,memoryFeedbackKernel G P Q (t-s) (Xv s)) =
      ∫ s in 0..t,asOp (L (t-s)) (Xv s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    change memoryFeedbackKernel (bernsteinHidden R₀ ω β n) (bernsteinInput R₀ n)
      (bernsteinOutput R₀ n T) (t-s) (Xv s) = _
    rw [split_bernstein_impulse _ _ _ _ _ _ _ (sub_nonneg.mpr hs.2)]
    change _ = asOp (asMatrix (explicitBernsteinKernel R₀ ω β n T (t-s))) _
    rw [asMatrix_toOp]
  rwa [hInt] at hh

#print axioms actual_matrix_model_ode

end MZResidue.Bernstein
