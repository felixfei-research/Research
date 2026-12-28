import LuRowlettActualExteriorAnnulusSequence
open Set Filter Metric Real MeasureTheory ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Pointwise
namespace LuRowlettLogPotential
noncomputable section

theorem chartCoordinateC1Binding (A:ℂ→Vector3) (X:Fin 3→ℂ→ℝ)
    (U:Set ℂ) (ho:IsOpen U) (z:ℂ) (hz:z∈U)
    (hA:ContDiffAt ℝ 1 A z) (hLink:∀ w∈U,∀ i,X i w=(A w) i):
    ∀ i,ContDiffAt ℝ 1 (X i) z:=by
  intro i
  let p:Vector3→L[ℝ]ℝ:=EuclideanSpace.proj i
  have hp:ContDiffAt ℝ 1 (fun w=>(A w) i) z:=by
    change ContDiffAt ℝ 1 (p ∘ A) z
    exact p.contDiff.contDiffAt.comp z hA
  apply hp.congr_of_eventuallyEq
  filter_upwards [show ∀ᶠ w in 𝓝 z,w∈U from ho.mem_nhds hz] with w hw
  exact hLink w hw i

theorem chartCoordinateGradientBinding (A:ℂ→Vector3) (X:Fin 3→ℂ→ℝ)
    (U:Set ℂ) (ho:IsOpen U) (z:ℂ) (hz:z∈U)
    (hA:DifferentiableAt ℝ A z) (hLink:∀ w∈U,∀ i,X i w=(A w) i):
    ∀ e,actualClassicalGradientVector X e z=(fderiv ℝ A z) e:=by
  intro e
  have hcomp:∀ i,fderiv ℝ (X i) z=(EuclideanSpace.proj (𝕜:=ℝ) i).comp (fderiv ℝ A z):=by
    intro i
    have hp:=((EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp z hA.hasFDerivAt)
    have he:X i=ᶠ[𝓝 z] (fun w=>(EuclideanSpace.proj (𝕜:=ℝ) i) (A w)):=by
      filter_upwards [show ∀ᶠ w in 𝓝 z,w∈U from ho.mem_nhds hz] with w hw
      exact hLink w hw i
    exact (hp.congr_of_eventuallyEq he).fderiv
  unfold actualClassicalGradientVector
  rw [←WithLp.toLp_ofLp 2 ((fderiv ℝ A z) e)]
  congr 1
  funext i
  unfold complexPartial
  rw [hcomp i,ContinuousLinearMap.comp_apply]
  rfl

theorem actualCoordinateConformalMetricBinding (A:ℂ→Vector3) (X:Fin 3→ℂ→ℝ)
    (U:Set ℂ) (ho:IsOpen U) (z:ℂ) (hz:z∈U)
    (hA:DifferentiableAt ℝ A z) (hLink:∀ w∈U,∀ i,X i w=(A w) i)
    (v:ℝ) (hConf:∀ e,‖fderiv ℝ A z e‖=Real.exp v*‖e‖):
    ‖actualClassicalGradientVector X 1 z‖^2=Real.exp (2*v) ∧
    ‖actualClassicalGradientVector X Complex.I z‖^2=Real.exp (2*v) ∧
    ⟪actualClassicalGradientVector X 1 z,actualClassicalGradientVector X Complex.I z⟫_ℝ=0:=by
  have hG:=chartCoordinateGradientBinding A X U ho z hz hA hLink
  rw [hG 1,hG Complex.I]
  have h1:=hConf 1
  have hi:=hConf Complex.I
  rw [norm_one,mul_one] at h1
  rw [Complex.norm_I,mul_one] at hi
  have hs:Real.exp (2*v)=(Real.exp v)^2:=by rw [mul_comm,Real.exp_mul,Real.rpow_two]
  have ha:=hConf (1+Complex.I)
  have he:‖(1:ℂ)+Complex.I‖^2=2:=by
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply,Complex.add_re,Complex.add_im]
  rw [map_add] at ha
  have hn:=norm_add_sq_real (fderiv ℝ A z 1) (fderiv ℝ A z Complex.I)
  rw [ha,mul_pow,he,h1,hi] at hn
  exact ⟨by rw [h1,hs],by rw [hi,hs],by linarith⟩

#print axioms chartCoordinateC1Binding
#print axioms actualCoordinateConformalMetricBinding
end
end LuRowlettLogPotential
