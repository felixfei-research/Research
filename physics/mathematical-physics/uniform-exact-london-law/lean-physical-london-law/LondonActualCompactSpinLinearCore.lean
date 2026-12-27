import LondonActualGlobalCompactRayleigh
import LondonComplexLpBridge
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {S:Type*}[Fintype S][DecidableEq S][Nonempty S]
variable (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ)

lemma londonPhysicalCompactPred_zero : londonPhysicalCompactPred A c (0:LondonRawSpinWave (S:=S)):=by
  refine ⟨fun σ=>⟨contDiff_const,HasCompactSupport.zero⟩,?_,?_⟩
  · intro i j h q σ
    change (0:ℂ)= -0
    simp
  · intro q σ
    change londonSpinMatrixAction A (0:(S→Fin 2)→ℂ) σ=c*0
    simp [londonSpinMatrixAction]

lemma londonPhysicalCompactPred_add
    (f g:LondonRawSpinWave (S:=S))(hf:londonPhysicalCompactPred A c f)(hg:londonPhysicalCompactPred A c g):
    londonPhysicalCompactPred A c (f+g):=by
  refine ⟨?_,?_,?_⟩
  · intro σ
    exact ⟨(hf.1 σ).1.add (hg.1 σ).1,(hf.1 σ).2.add (hg.1 σ).2⟩
  · intro i j hij q σ
    change f (fun k=>q (Equiv.swap i j k)) (fun k=>σ (Equiv.swap i j k))+
      g (fun k=>q (Equiv.swap i j k)) (fun k=>σ (Equiv.swap i j k))= -(f q σ+g q σ)
    rw [hf.2.1 i j hij q σ,hg.2.1 i j hij q σ,neg_add]
  · intro q σ
    change londonSpinMatrixAction A (fun t=>f q t+g q t) σ=c*(f q σ+g q σ)
    have H:londonSpinMatrixAction A (fun t=>f q t+g q t) σ=
      londonSpinMatrixAction A (f q) σ+londonSpinMatrixAction A (g q) σ:=by
      unfold londonSpinMatrixAction
      simp only [mul_add,Finset.sum_add_distrib]
    rw [H,hf.2.2 q σ,hg.2.2 q σ,mul_add]

/-- The literal compact C¹ physical spin sector is a complex vector
space, with the given antisymmetry and spin eigenspace constraints. -/
def londonCompactSpinCore : Submodule ℂ (LondonRawSpinWave (S:=S)) where
  carrier:={f | londonPhysicalCompactPred A c f}
  zero_mem':=londonPhysicalCompactPred_zero A c
  add_mem':=fun hf hg=>londonPhysicalCompactPred_add A c _ _ hf hg
  smul_mem':=fun a f hf=>londonPhysicalCompactPred_scale A c a f hf

abbrev LondonCompactSpinCore := ↥(londonCompactSpinCore A c)
variable {A c}
variable (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
lemma londonCompactSpinCore_smooth (f:LondonCompactSpinCore A c)(σ:S→Fin 2):
    ContDiff ℝ 1 (fun q=>f.val q σ):=(f.property.1 σ).1
lemma londonCompactSpinCore_compact (f:LondonCompactSpinCore A c)(σ:S→Fin 2):
    HasCompactSupport (fun q=>f.val q σ):=(f.property.1 σ).2

def londonCompactSpinCore_weak (b:Fin 3→LondonSpace)(f:LondonCompactSpinCore A c):
    LondonPhysicalWeakSpinData (S:=S) μ b:=
  londonCompactWeakData μ b f.val (londonCompactSpinCore_smooth f) (londonCompactSpinCore_compact f)

def londonCompactSpinMassLinear (σ:S→Fin 2):
    LondonCompactSpinCore A c→ₗ[ℂ] Lp ℂ 2 (londonManyMeasure μ S) where
  toFun f:=((londonCompactSpinCore_smooth f σ).continuous.memLp_of_hasCompactSupport (londonCompactSpinCore_compact f σ)).toLp _
  map_add' f g:=MemLp.toLp_add
    ((londonCompactSpinCore_smooth f σ).continuous.memLp_of_hasCompactSupport (londonCompactSpinCore_compact f σ))
    ((londonCompactSpinCore_smooth g σ).continuous.memLp_of_hasCompactSupport (londonCompactSpinCore_compact g σ))
  map_smul' a f:=MemLp.toLp_const_smul a
    ((londonCompactSpinCore_smooth f σ).continuous.memLp_of_hasCompactSupport (londonCompactSpinCore_compact f σ))

lemma londonCompactSpinGrad_add (b:Fin 3→LondonSpace)(f g:LondonCompactSpinCore A c)(σ:S→Fin 2)(i:S)(j:Fin 3)(q:S→LondonSpace):
    fderiv ℝ (fun x=>(f+g).val x σ) q (Pi.single i (b j))=
      fderiv ℝ (fun x=>f.val x σ) q (Pi.single i (b j))+
      fderiv ℝ (fun x=>g.val x σ) q (Pi.single i (b j)):=by
  exact congrArg (fun D:(S→LondonSpace)→L[ℝ]ℂ=>D (Pi.single i (b j)))
    (((londonCompactSpinCore_smooth f σ).differentiable le_rfl q).hasFDerivAt.add
      ((londonCompactSpinCore_smooth g σ).differentiable le_rfl q).hasFDerivAt).fderiv

lemma londonCompactSpinGrad_smul (b:Fin 3→LondonSpace)(a:ℂ)(f:LondonCompactSpinCore A c)(σ:S→Fin 2)(i:S)(j:Fin 3)(q:S→LondonSpace):
    fderiv ℝ (fun x=>(a•f).val x σ) q (Pi.single i (b j))=
      a • fderiv ℝ (fun x=>f.val x σ) q (Pi.single i (b j)):=by
  exact congrArg (fun D:(S→LondonSpace)→L[ℝ]ℂ=>D (Pi.single i (b j)))
    (((londonCompactSpinCore_smooth f σ).differentiable le_rfl q).hasFDerivAt.const_smul a).fderiv

def londonCompactSpinGradLinear (b:Fin 3→LondonSpace)(σ:S→Fin 2)(i:S)(j:Fin 3):
    LondonCompactSpinCore A c→ₗ[ℂ] Lp ℂ 2 (londonManyMeasure μ S) where
  toFun f:=((londonCompactSpinCore_weak μ b f).slopes_memLp σ i j).toLp _
  map_add' f g:=by
    rw [←MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Eventually.of_forall (londonCompactSpinGrad_add b f g σ i j)
  map_smul' a f:=by
    rw [←MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Eventually.of_forall (londonCompactSpinGrad_smul b a f σ i j)

theorem londonCompactSpinMass_norm (σ:S→Fin 2)(f:LondonCompactSpinCore A c):
    ‖londonCompactSpinMassLinear μ σ f‖^2=∫q,‖f.val q σ‖^2 ∂londonManyMeasure μ S:=by
  rw [LondonOperator.lpL2_complex_norm_sq]
  unfold londonCompactSpinMassLinear
  apply integral_congr_ae
  filter_upwards [((londonCompactSpinCore_smooth f σ).continuous.memLp_of_hasCompactSupport (londonCompactSpinCore_compact f σ)).coeFn_toLp] with q hq
  exact congrArg (fun z:ℂ=>‖z‖^2) hq

theorem londonCompactSpinGrad_norm (b:Fin 3→LondonSpace)(σ:S→Fin 2)(i:S)(j:Fin 3)(f:LondonCompactSpinCore A c):
    ‖londonCompactSpinGradLinear μ b σ i j f‖^2=
      ∫q,‖fderiv ℝ (fun x=>f.val x σ) q (Pi.single i (b j))‖^2 ∂londonManyMeasure μ S:=by
  rw [LondonOperator.lpL2_complex_norm_sq]
  unfold londonCompactSpinGradLinear
  apply integral_congr_ae
  filter_upwards [((londonCompactSpinCore_weak μ b f).slopes_memLp σ i j).coeFn_toLp] with q hq
  exact congrArg (fun z:ℂ=>‖z‖^2) hq

#print axioms londonCompactSpinCore
#print axioms londonCompactSpinMass_norm
#print axioms londonCompactSpinGrad_norm
end
end LondonLower
