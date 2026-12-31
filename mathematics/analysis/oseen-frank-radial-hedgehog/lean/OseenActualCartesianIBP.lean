import OseenActualTangentJetAlgebra
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
open MeasureTheory
noncomputable section
namespace OseenStability
def basis (j : Fin 3) : V := Pi.single j 1
def pd (f : V→ℝ) (j : Fin 3) (x:V) := fderiv ℝ f x (basis j)
theorem pd_cont (f:V→ℝ) (hf:ContDiff ℝ 1 f) (j:Fin 3) :
    Continuous (pd f j) := (hf.continuous_fderiv le_rfl).clm_apply continuous_const
theorem pd_support (f:V→ℝ) (hf:HasCompactSupport f) (j:Fin 3) :
    HasCompactSupport (pd f j) :=
  (hf.fderiv ℝ).comp_left (g:=fun L:V→L[ℝ]ℝ=>L (basis j)) rfl
theorem pd_smooth (f:V→ℝ) (hf:ContDiff ℝ 2 f) (j:Fin 3) :
    ContDiff ℝ 1 (pd f j) := by
  unfold pd
  exact (hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const

theorem pd_comm (f:V→ℝ) (hf:ContDiff ℝ 2 f) (i j:Fin 3) (x:V) :
    pd (pd f i) j x=pd (pd f j) i x := by
  have hs := (hf.contDiffAt (x:=x)).isSymmSndFDerivAt (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) x
  have hi := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (c:=basis i) x)
  have hj := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (c:=basis j) x)
  unfold pd
  rw [hi.fderiv,hj.fderiv]
  simpa using hs (basis j) (basis i)

set_option maxHeartbeats 800000 in
theorem actual_ibp (f g:V→ℝ) (hf:ContDiff ℝ 1 f) (hg:ContDiff ℝ 1 g)
    (hc:HasCompactSupport f) (hd:HasCompactSupport g) (j:Fin 3) :
    (∫ x,f x*pd g j x) = -(∫ x,pd f j x*g x) := by
  have hi : Integrable (fun x : V=>pd f j x*g x) volume := by
    have hc' : HasCompactSupport (fun x : V=>pd f j x*g x) := by
      exact HasCompactSupport.mul_right (f':=g) (pd_support f hc j)
    exact ((pd_cont f hf j).mul hg.continuous).integrable_of_hasCompactSupport hc'
  have hj : Integrable (fun x : V=>f x*pd g j x) volume := by
    have hc' : HasCompactSupport (fun x : V=>f x*pd g j x) :=
      HasCompactSupport.mul_right (f':=pd g j) hc
    exact (hf.continuous.mul (pd_cont g hg j)).integrable_of_hasCompactSupport hc'
  have hk : Integrable (fun x : V=>f x*g x) volume := by
    exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f':=g) hc)
  unfold pd at *
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (v:=basis j) hi hj hk (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))

theorem actual_mixed_ibp (f g:V→ℝ) (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g)
    (hc:HasCompactSupport f) (hd:HasCompactSupport g) (i j:Fin 3) :
    (∫ x,pd f i x*pd g j x) = ∫ x,pd f j x*pd g i x := by
  have h1:=actual_ibp f (pd g j) (hf.of_le (by norm_num)) (pd_smooth g hg j) hc (pd_support g hd j) i
  have h2:=actual_ibp f (pd g i) (hf.of_le (by norm_num)) (pd_smooth g hg i) hc (pd_support g hd i) j
  simp only [pd_comm g hg j i] at h1
  linarith
#print axioms actual_mixed_ibp
end OseenStability
