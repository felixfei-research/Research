import ScottFiniteDimFourierAdjoint
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Const

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {d:ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def dirDeriv (G:(Space d)→H)(e:(Space d))(x:(Space d)):H := fderiv ℝ G x e

def derivMultiplier (k e:(Space d)):ℂ := (2*Real.pi*I:ℂ)*⟪k,e⟫_ℝ

def lapMultiplier (k:(Space d)):ℝ := (2*Real.pi)^2*‖k‖^2

def negLap (G:(Space d)→H)(x:(Space d)):H :=
  -∑ i:Fin d, dirDeriv (dirDeriv G (EuclideanSpace.basisFun (Fin d) ℝ i)) (EuclideanSpace.basisFun (Fin d) ℝ i) x

theorem phase_fderiv (k e x:(Space d)):
    fderiv ℝ (canonicalPhase k) x e=-(derivMultiplier k e)*canonicalPhase k x :=by
  let L:(Space d)→L[ℝ] ℂ := (-2*Real.pi*I:ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ k))
  have hfun:canonicalPhase k=fun y=>Complex.exp (L y):=by
    funext y
    unfold canonicalPhase L
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
      smul_eq_mul,innerSL_apply,real_inner_comm k y]
    push_cast
    ring
  rw [hfun,(L.hasFDerivAt.cexp).fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,L,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,innerSL_apply,derivMultiplier]
  ring

theorem fourier_dirDeriv (G:(Space d)→H)(e:(Space d))(hG:Integrable G)
    (hD:Differentiable ℝ G)(hDInt:Integrable (fderiv ℝ G))(k:(Space d)):
    𝓕 (dirDeriv G e) k=derivMultiplier k e • 𝓕 G k := by
  rw [canonicalFourier_eq,canonicalFourier_eq]
  unfold dirDeriv
  have h0:=phase_density_integrable G hG k
  have h1:=phase_density_integrable (fun x=>fderiv ℝ G x e) (hDInt.apply_continuousLinearMap e) k
  have h2:Integrable (fun x=>fderiv ℝ (canonicalPhase k) x e • G x):=by
    simp_rw [phase_fderiv,←smul_smul]
    exact h0.smul (-(derivMultiplier k e))
  rw [integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h2 h1 h0
    (by
      let L:(Space d)→L[ℝ] ℂ := (-2*Real.pi*I:ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ k))
      have he:canonicalPhase k=fun y=>Complex.exp (L y):=by
        funext y
        unfold canonicalPhase L
        simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
          smul_eq_mul,innerSL_apply,real_inner_comm k y]
        push_cast
        ring
      rw [he]
      exact fun x=>(L.hasFDerivAt.cexp).differentiableAt) hD]
  simp_rw [phase_fderiv,←smul_smul,neg_smul,integral_neg,neg_neg,integral_smul]

theorem smooth_dirDeriv_contDiff (G:(Space d)→H)(hG:ContDiff ℝ 2 G)(e:(Space d)):
    ContDiff ℝ 1 (dirDeriv G e) := by
  unfold dirDeriv
  exact (hG.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1≤2)).clm_apply contDiff_const

theorem smooth_dirDeriv_support (G:(Space d)→H)(hG:HasCompactSupport G)(e:(Space d)):
    HasCompactSupport (dirDeriv G e) :=
  hG.fderiv_apply ℝ e

theorem derivMultiplier_square (k e:(Space d)):
    -(derivMultiplier k e)^2=((↑((2*Real.pi)^2*⟪k,e⟫_ℝ^2 : ℝ)):ℂ) := by
  unfold derivMultiplier
  push_cast
  rw [mul_pow, show (2*↑Real.pi*I:ℂ)^2 = -(2*↑Real.pi)^2 by rw [mul_pow,Complex.I_sq];ring]
  ring

theorem smooth_fourier_negLap (G:(Space d)→H)(hC:ContDiff ℝ 2 G)
    (hS:HasCompactSupport G)(k:(Space d)):
    𝓕 (negLap G) k=lapMultiplier k • 𝓕 G k := by
  have hG:Integrable G:=hC.continuous.integrable_of_hasCompactSupport hS
  have hD:Differentiable ℝ G:=hC.differentiable (by norm_num)
  have hDi:Integrable (fderiv ℝ G) := (hC.continuous_fderiv (by norm_num)).integrable_of_hasCompactSupport (hS.fderiv ℝ)
  let e : Fin d→(Space d):=EuclideanSpace.basisFun (Fin d) ℝ
  let d2:=fun i:Fin d=>dirDeriv (dirDeriv G (e i)) (e i)
  have hI : ∀ i,Integrable (d2 i) := by
    intro i
    have hC1:=smooth_dirDeriv_contDiff G hC (e i)
    have hS1:=smooth_dirDeriv_support G hS (e i)
    exact ((hC1.continuous_fderiv (by norm_num)).integrable_of_hasCompactSupport (hS1.fderiv ℝ)).apply_continuousLinearMap _
  have hE : ∀ i, 𝓕 (d2 i) k = ((derivMultiplier k (e i))^2) • 𝓕 G k := by
    intro i
    have hC1:=smooth_dirDeriv_contDiff G hC (e i)
    have hS1:=smooth_dirDeriv_support G hS (e i)
    have h1:Integrable (dirDeriv G (e i)):=hC1.continuous.integrable_of_hasCompactSupport hS1
    have h1D:Differentiable ℝ (dirDeriv G (e i)):=hC1.differentiable (by norm_num)
    have h1Di:Integrable (fderiv ℝ (dirDeriv G (e i))):=
      (hC1.continuous_fderiv (by norm_num)).integrable_of_hasCompactSupport (hS1.fderiv ℝ)
    change 𝓕 (dirDeriv (dirDeriv G (e i)) (e i)) k=_
    rw [fourier_dirDeriv _ _ h1 h1D h1Di,fourier_dirDeriv G (e i) hG hD hDi,smul_smul,pow_two]
  rw [canonicalFourier_eq]
  change (∫ x:(Space d),canonicalPhase k x • (-∑ i:Fin d,d2 i x))=_
  simp only [smul_neg,Finset.smul_sum,integral_neg]
  rw [integral_finset_sum Finset.univ (fun i _=>phase_density_integrable _ (hI i) k)]
  simp_rw [←canonicalFourier_eq,hE,←Finset.sum_smul,←neg_smul,←Finset.sum_neg_distrib,derivMultiplier_square]
  rw [←Complex.ofReal_sum]
  have hBasis:∑ i:Fin d,⟪k,e i⟫_ℝ^2=‖k‖^2 :=
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_inner_left k
  rw [←Finset.mul_sum,hBasis]
  rfl

theorem fourier_sub_actual (G J:(Space d)→H)(hG:Integrable G)(hJ:Integrable J)(k:(Space d)):
    𝓕 (fun x=>G x-J x) k=𝓕 G k-𝓕 J k:=by
  simp only [canonicalFourier_eq,smul_sub]
  exact integral_sub (phase_density_integrable G hG k) (phase_density_integrable J hJ k)

theorem actual_fourier_l1_tendsto (G:(Space d)→H)(seq:ℕ→(Space d)→H)
    (hG:Integrable G)(hs:∀ n,Integrable (seq n))
    (hErr:Tendsto (fun n=>∫ x:(Space d),‖seq n x-G x‖) atTop (𝓝 0))(k:(Space d)):
    Tendsto (fun n=>𝓕 (seq n) k) atTop (𝓝 (𝓕 G k)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _=>norm_nonneg _) _ hErr
  intro n
  rw [←fourier_sub_actual _ _ (hs n) hG k]
  exact canonicalFourier_norm_bound _ k

/-- The actual Fourier multiplier of a weak tagged Laplacian is deduced
from smooth compactly supported approximants converging in actual L¹
in both the G and Laplacian rows. The existence of this physical
approximation is explicit here, not the multiplier identity. -/
theorem actual_weak_fourier_negLap (G T:(Space d)→H)(seq:ℕ→(Space d)→H)
    (hG:Integrable G)(hT:Integrable T)
    (hC:∀ n,ContDiff ℝ 2 (seq n))(hS:∀ n,HasCompactSupport (seq n))
    (hErr:Tendsto (fun n=>∫ x:(Space d),‖seq n x-G x‖) atTop (𝓝 0))
    (hLapErr:Tendsto (fun n=>∫ x:(Space d),‖negLap (seq n) x-T x‖) atTop (𝓝 0))
    (k:(Space d)):
    𝓕 T k=lapMultiplier k • 𝓕 G k := by
  have hI:∀ n,Integrable (seq n):=fun n=>(hC n).continuous.integrable_of_hasCompactSupport (hS n)
  have hIT:∀ n,Integrable (negLap (seq n)):=by
    intro n
    unfold negLap
    apply Integrable.neg
    apply integrable_finset_sum
    intro i _
    let e:=EuclideanSpace.basisFun (Fin d) ℝ i
    have hC1:=smooth_dirDeriv_contDiff (seq n) (hC n) e
    have hS1:=smooth_dirDeriv_support (seq n) (hS n) e
    exact ((hC1.continuous_fderiv (by norm_num)).integrable_of_hasCompactSupport (hS1.fderiv ℝ)).apply_continuousLinearMap _
  have h1:=actual_fourier_l1_tendsto G seq hG hI hErr k
  have h2:=actual_fourier_l1_tendsto T (fun n=>negLap (seq n)) hT hIT hLapErr k
  have h3:Tendsto (fun n=>𝓕 (negLap (seq n)) k) atTop (𝓝 (lapMultiplier k • 𝓕 G k)):=by
    refine (tendsto_const_nhds.smul h1).congr ?_
    intro n
    exact (smooth_fourier_negLap (seq n) (hC n) (hS n) k).symm
  exact tendsto_nhds_unique h2 h3

end
end ScottKinetic
#print axioms ScottKinetic.fourier_dirDeriv
#print axioms ScottKinetic.smooth_fourier_negLap
#print axioms ScottKinetic.actual_weak_fourier_negLap
