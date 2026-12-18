import TFIMDipoleWeakProjection
import TFIMDipoleGaussianBallConvolution

namespace SignedTFIM
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
theorem gaussSmearFlux_smooth {ι : Type*} [Fintype ι] (a b r : ℝ)
    (c v : ι → GaussianE) : ContDiff ℝ GaussSmoothness (gaussSmearFlux a b r c v) := by
  have hscalar (s : ℝ) (d : GaussianE) :
      ContDiff ℝ GaussSmoothness (fun x => gaussBallScalar s d x r) := by
    apply gaussianCompact_contDiff_smooth volume (closedBall d r) (isCompact_closedBall d r)
      isClosed_closedBall.measurableSet measure_closedBall_lt_top.ne (fun p => gaussK s (p.1-p.2))
    have h : ContDiff ℝ GaussSmoothness (fun p : GaussianE×GaussianE => ‖p.1-p.2‖^2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_snd)
    unfold gaussK
    exact (contDiff_const.mul h).neg.exp
  unfold gaussSmearFlux
  apply ContDiff.sum
  intro i _
  unfold gaussBallFluxField
  exact (((contDiff_const.mul (hscalar b (c i))).add (contDiff_const.mul (hscalar a (c i)))).smul contDiff_const)
theorem gaussSmearWeakLaplacian_eq_div {ι : Type*} [Fintype ι] (a b r : ℝ)
    (hab : a≤b) (c v : ι → GaussianE) :
    dipoleWeakLaplacian (gaussSmearPotential a b r c v) =
      dipoleWeakDiv (gaussSmearFlux a b r c v) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  funext x
  have hPot := gaussSmearPotential_smooth a b r c v
  have hFlux := gaussSmearFlux_smooth a b r c v
  have h1 (i : Fin 3) : DifferentiableAt ℝ (fun y => fderiv ℝ (gaussSmearPotential a b r c v) y (e i)) x :=
    (((contDiff_infty_iff_fderiv.mp hPot).2.clm_apply contDiff_const).differentiable (by norm_num) x)
  have h2 (i : Fin 3) : DifferentiableAt ℝ (fun y => gaussSmearFlux a b r c v y i) x := by
    let P : GaussianE →L[ℝ] ℝ := PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i
    exact P.differentiableAt.comp x (hFlux.differentiable (by norm_num [GaussSmoothness]) x)
  change (∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ (gaussSmearPotential a b r c v) y (e i)) x (e i)) =
    ∑ i : Fin 3,fderiv ℝ (fun y => gaussSmearFlux a b r c v y i) x (e i)
  simp_rw [gauss_fderiv_apply_eq_line_deriv _ _ _ (h1 _),gauss_fderiv_apply_eq_line_deriv _ _ _ (h2 _),
    gaussSmearPotential_fderiv_apply]
  exact gaussSmearPotential_trace_identity a b r hab c v x
theorem gaussSmearGradient_memLp {ι : Type*} [Fintype ι] (a b r : ℝ)
    (ha : 0<a) (hab : a≤b) (c v : ι → GaussianE) :
    MemLp (dipoleWeakGradient (gaussSmearPotential a b r c v)) 2 volume := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let U := gaussSmearPotential a b r c v
  have he (x : GaussianE) : dipoleWeakGradient U x =
      ∑ j : Fin 3, (fderiv ℝ U x (e j)) • e j := by
    rw [←e.sum_repr' (dipoleWeakGradient U x)]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  change MemLp (dipoleWeakGradient U) 2 volume
  rw [show dipoleWeakGradient U = (fun x => ∑ j : Fin 3, (fderiv ℝ U x (e j)) • e j) from funext he]
  apply memLp_finset_sum
  intro j _
  exact ((gaussSmearPotential_memLp a b r ha hab c v (e j)).2).continuousLinearMap_comp
    (ContinuousLinearMap.toSpanSingleton ℝ (e j))
theorem gaussSmearPoissonEnergyNorm {ι : Type*} [Fintype ι] (a b r : ℝ)
    (ha : 0<a) (hab : a≤b) (c v : ι → GaussianE) :
    ‖(gaussSmearGradient_memLp a b r ha hab c v).toLp _‖ ≤
      ‖(gaussSmearFlux_memLp a b r ha (ha.trans_le hab) c v).toLp _‖ :=
  dipole_weak_norm_from_smooth_laplacian_eq_div _ _
    (gaussSmearPotential_smooth a b r c v) ((gaussSmearFlux_smooth a b r c v).of_le (by norm_num [GaussSmoothness]))
    (gaussSmearPotential_memLp a b r ha hab c v 0).1 (gaussSmearGradient_memLp a b r ha hab c v)
    (gaussSmearFlux_memLp a b r ha (ha.trans_le hab) c v) (gaussSmearWeakLaplacian_eq_div a b r hab c v)
#print axioms gaussSmearPoissonEnergyNorm
end SignedTFIM

