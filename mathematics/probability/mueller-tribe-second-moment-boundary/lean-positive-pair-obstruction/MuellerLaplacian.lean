import MuellerMollifierDerivative
open MeasureTheory Filter Set Metric InnerProductSpace
open scoped Topology Pointwise Convolution
namespace MuellerPair

variable {d : ℕ}

theorem local_mollifier_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {φ : Euc d→F}
    (hφc : HasCompactSupport φ) (hφ : Continuous φ) (x : Euc d) :
    Integrable (fun z => φ (x-z)) ν := by
  have h := hφc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
    (locallyIntegrable_const (1:ℝ)) hφ x (μ:=ν)
  simpa [MeasureTheory.ConvolutionExistsAt,ContinuousLinearMap.lsmul_apply] using h

theorem euclidean_laplace_trace (f : Euc d→ℝ) (x : Euc d) :
    laplacian f x = ∑ i,
      fderiv ℝ (fderiv ℝ f) x ((stdOrthonormalBasis ℝ (Euc d)) i) ((stdOrthonormalBasis ℝ (Euc d)) i) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_congr rfl (fun i _ => (bilinearIteratedFDerivTwo_eq_iteratedFDeriv
    f x ((stdOrthonormalBasis ℝ (Euc d)) i) ((stdOrthonormalBasis ℝ (Euc d)) i)).symm)

set_option maxHeartbeats 1000000 in
theorem local_mollifier_laplacian (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν]
    {φ : Euc d→ℝ} (hφc : HasCompactSupport φ) (hφ : ContDiff ℝ 2 φ) (x : Euc d) :
    (laplacian (localMollification ν φ)) x = localMollification ν (laplacian φ) x := by
  let b := stdOrthonormalBasis ℝ (Euc d)
  let I := Fin (Module.finrank ℝ (Euc d))
  let D := fderiv ℝ φ
  let U := localMollification ν φ
  have hD1 : ContDiff ℝ 1 D := hφ.fderiv_right (by norm_num)
  have hDc : HasCompactSupport D := hφc.fderiv ℝ
  have hEq : fderiv ℝ U = localMollification ν D :=
    funext (fun y => (local_mollifier_derivative ν hφc (hφ.of_le (by norm_num)) y).fderiv)
  have hEval (i : I) (y : Euc d) : (fderiv ℝ U y) (b i) =
      localMollification ν (fun z => D z (b i)) y := by
    rw [hEq]
    exact ContinuousLinearMap.integral_apply (local_mollifier_integrable ν hDc hD1.continuous y) (b i)
  let Ev (i : I) : (Euc d→L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (b i)
  have hφi1 (i : I) : ContDiff ℝ 1 (fun z => D z (b i)) := hD1.clm_apply contDiff_const
  have hφic (i : I) : HasCompactSupport (fun z => D z (b i)) := hDc.comp_left (map_zero (Ev i))
  have hχ (i : I) (z : Euc d) :
      fderiv ℝ (fun y => D y (b i)) z = (Ev i).comp (fderiv ℝ D z) :=
    ((Ev i).hasFDerivAt.comp z ((hD1.differentiable le_rfl z).hasFDerivAt)).fderiv
  have hU : DifferentiableAt ℝ (fderiv ℝ U) x := by
    rw [hEq]
    exact (local_mollifier_derivative ν hDc hD1 x).differentiableAt
  have hLin (i : I) :
      fderiv ℝ (fun y => fderiv ℝ U y (b i)) x = (Ev i).comp (fderiv ℝ (fderiv ℝ U) x) :=
    ((Ev i).hasFDerivAt.comp x hU.hasFDerivAt).fderiv
  let F (i : I) (z : Euc d) := fderiv ℝ D (x-z) (b i) (b i)
  have hTerm (i : I) :
      fderiv ℝ (fderiv ℝ U) x (b i) (b i) = ∫ z,F i z ∂ν := by
    have he := (local_mollifier_derivative ν (hφic i) (hφi1 i) x).fderiv
    rw [←funext (hEval i),hLin i] at he
    have h := congrFun (congrArg DFunLike.coe he) (b i)
    change _ = (∫ z, fderiv ℝ (fun y => D y (b i)) (x-z) ∂ν) (b i) at h
    rw [ContinuousLinearMap.integral_apply (local_mollifier_integrable ν ((hφic i).fderiv ℝ)
      ((hφi1 i).continuous_fderiv le_rfl) x)] at h
    simpa only [hχ,ContinuousLinearMap.comp_apply,F] using h
  have hf (i : I) : Integrable (F i) ν := by
    have hi := (local_mollifier_integrable ν ((hφic i).fderiv ℝ)
      ((hφi1 i).continuous_fderiv le_rfl) x).apply_continuousLinearMap (b i)
    simpa only [hχ,ContinuousLinearMap.comp_apply,F] using hi
  rw [euclidean_laplace_trace]
  unfold localMollification
  simp_rw [euclidean_laplace_trace φ]
  rw [integral_finset_sum _ (fun i _ => hf i)]
  exact Finset.sum_congr rfl (fun i _ => hTerm i)

end MuellerPair
