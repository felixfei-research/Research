import LuRowlettActualC1UnitNormal
open Set Filter Metric Real MeasureTheory
open scoped Topology InnerProductSpace Pointwise
namespace LuRowlettLogPotential
noncomputable section

theorem originalUnitNormalNorm (X:Fin 3→ℂ→ℝ) (z:ℂ)
    (hImm:∀ α β:ℝ,(∀ i,α*complexPartial (X i) 1 z+β*complexPartial (X i) Complex.I z=0)→α=0∧β=0):
    ‖(WithLp.toLp 2 (fun i=>originalUnitNormal X i z):Vector3)‖=1:=by
  have hp:0<chartNormalSq X z:=surfaceCrossSqPositive _ _ hImm
  have hs:0<Real.sqrt (chartNormalSq X z):=Real.sqrt_pos.mpr hp
  have hSq:‖(WithLp.toLp 2 (fun i=>originalUnitNormal X i z):Vector3)‖^2=1:=by
    rw [vector3NormSqSum,Fin.sum_univ_three]
    simp only [Real.norm_eq_abs,sq_abs,originalUnitNormal,div_pow,←add_div]
    change chartNormalSq X z/(Real.sqrt (chartNormalSq X z))^2=1
    rw [Real.sq_sqrt hp.le,div_self hp.ne']
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i=>originalUnitNormal X i z):Vector3)]

theorem surfaceCrossTangency (a b:Fin 3→ℝ) (d:ℝ):
    (∑ i:Fin 3,surfaceCross a b i/d*a i)=0 ∧
    (∑ i:Fin 3,surfaceCross a b i/d*b i)=0:=by
  constructor
  · rw [Fin.sum_univ_three]
    change (a 1*b 2-a 2*b 1)/d*a 0+(a 2*b 0-a 0*b 2)/d*a 1+(a 0*b 1-a 1*b 0)/d*a 2=0
    ring
  · rw [Fin.sum_univ_three]
    change (a 1*b 2-a 2*b 1)/d*b 0+(a 2*b 0-a 0*b 2)/d*b 1+(a 0*b 1-a 1*b 0)/d*b 2=0
    ring

theorem originalUnitNormalTangency (X:Fin 3→ℂ→ℝ) (z:ℂ):
    (∑ i:Fin 3,originalUnitNormal X i z*complexPartial (X i) 1 z)=0 ∧
    (∑ i:Fin 3,originalUnitNormal X i z*complexPartial (X i) Complex.I z)=0 :=
  surfaceCrossTangency (chartTangent X 1 z) (chartTangent X Complex.I z) (Real.sqrt (chartNormalSq X z))

def surfaceNormalZeroExtension (U:Set ℂ) (N:Fin 3→ℂ→ℝ) (i:Fin 3):ℂ→ℝ:= U.indicator (N i)

/-- A C² original immersion and C¹ transition suffice locally for the actual
oriented normal of the weaker conformal chart. The normal representative on
the open end agrees locally with the transported cross product, with an
orientation sign constant near each point. Its zero extension is measurable
and C¹ at every point of the actual open chart; global differentiability
across the puncture is not required. -/
theorem actualConformalNormalZeroExtensionRegular (U:Set ℂ) (hU:IsOpen U) (N:Fin 3→ℂ→ℝ)
    (hLocal:∀ z∈U,∃ (X:Fin 3→ℂ→ℝ) (φ:ℂ→ℂ) (σ:ℝ),
      ContDiffAt ℝ 1 φ z ∧ (∀ i,ContDiffAt ℝ 2 (X i) (φ z)) ∧
      (∀ α β:ℝ,(∀ i,α*complexPartial (X i) 1 (φ z)+β*complexPartial (X i) Complex.I (φ z)=0)→α=0∧β=0) ∧
      (σ=1∨σ= -1) ∧
      (∀ i,N i=ᶠ[𝓝 z](fun w=>σ*originalUnitNormal X i (φ w)))):
    ∀ i,Measurable (surfaceNormalZeroExtension U N i) ∧
      (∀ z∈U,ContDiffAt ℝ 1 (surfaceNormalZeroExtension U N i) z) ∧
      (∀ e,Measurable (complexPartial (surfaceNormalZeroExtension U N i) e)):=by
  intro i
  have hr:∀ z∈U,ContDiffAt ℝ 1 (N i) z:=by
    intro z hz
    obtain ⟨X,φ,σ,hφ,hX,hImm,_,hEq⟩:=hLocal z hz
    exact (contDiffAt_const.mul (conformalTransportedNormalC1 X φ z hφ hX hImm i)).congr_of_eventuallyEq (hEq i)
  have hc:ContinuousOn (N i) U:=fun z hz=>(hr z hz).continuousAt.continuousWithinAt
  have hmeas:Measurable (surfaceNormalZeroExtension U N i):=by
    classical
    exact hc.measurable_piecewise (g:=fun _=>0) continuousOn_const hU.measurableSet
  have hReg:∀ z∈U,ContDiffAt ℝ 1 (surfaceNormalZeroExtension U N i) z:=by
    intro z hz
    apply (hr z hz).congr_of_eventuallyEq
    filter_upwards [show ∀ᶠ w in 𝓝 z,w∈U from hU.mem_nhds hz] with w hw
    exact indicator_of_mem hw _
  refine ⟨hmeas,hReg,?_⟩
  intro e
  unfold complexPartial
  exact ((ContinuousLinearMap.apply ℝ ℝ e).measurable).comp (measurable_fderiv ℝ (surfaceNormalZeroExtension U N i))

theorem c1NormalRegularOnClosedAnnuli (N:ℂ→ℝ) (U:Set ℂ) (hC:∀ z∈U,ContDiffAt ℝ 1 N z)
    (r:ℝ) (hSubset:r • closedAnnulus⊆U):
    ContinuousOn N (r • closedAnnulus) ∧ (∀ z∈r • closedAnnulus,DifferentiableAt ℝ N z) ∧
    ContinuousOn (fderiv ℝ N) (r • closedAnnulus):=by
  refine ⟨?_,?_,?_⟩
  · intro z hz;exact (hC z (hSubset hz)).continuousAt.continuousWithinAt
  · intro z hz;exact (hC z (hSubset hz)).differentiableAt (by norm_num)
  · intro z hz
    exact ((hC z (hSubset hz)).fderiv_right (show (0:WithTop ℕ∞)+1≤1 by norm_num)).continuousAt.continuousWithinAt

#print axioms originalUnitNormalNorm
#print axioms originalUnitNormalTangency
#print axioms actualConformalNormalZeroExtensionRegular
#print axioms c1NormalRegularOnClosedAnnuli
end
end LuRowlettLogPotential
