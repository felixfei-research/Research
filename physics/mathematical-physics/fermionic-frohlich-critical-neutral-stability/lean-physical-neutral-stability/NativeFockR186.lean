import NativeFockR184
noncomputable section
set_option maxHeartbeats 1600000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap Convolution
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {V W:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
  [NormedAddCommGroup W][NormedSpace ℝ W][FiniteDimensional ℝ W][MeasurableSpace W][BorelSpace W]
variable (μ:Measure W)

def physicalCompactContraction (u:W→ℂ)(v:V×W→ℂ)(y:V):ℂ:=∫z,u z*v (y,z) ∂μ

/-- Integrating a compact smooth joint test against any locally integrable
spectator (including a pure Fourier phase) gives a genuine compact smooth
test in the remaining variable. Parameter convolution, not a formally
asserted differentiation under an integral. -/
theorem physical_compact_contraction_smooth (u:W→ℂ)(hu:LocallyIntegrable u μ)
    (v:V×W→ℂ)(hv:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) v)(hc:HasCompactSupport v):
    ContDiff ℝ (↑(⊤:ENat):WithTop ENat) (physicalCompactContraction μ u v)∧
      HasCompactSupport (physicalCompactContraction μ u v):=by
  let K:= (fun z:V×W=>-z.2) '' tsupport v
  have hK:IsCompact K:=hc.isCompact.image continuous_snd.neg
  let g:=fun y:V=>fun w:W=>v (y,-w)
  have hg:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) (uncurry g):=
    hv.comp (contDiff_fst.prodMk contDiff_snd.neg)
  have hgs:∀ y:V,∀ w:W,y∈(univ:Set V)→w∉K→g y w=0:=by
    intro y w _ hw
    by_contra h
    apply hw
    exact ⟨(y,-w),subset_tsupport _ h,by simp⟩
  have H:=contDiffOn_convolution_right_with_param (ContinuousLinearMap.mul ℝ ℂ) isOpen_univ hK hgs hu hg.contDiffOn
  rw [univ_prod_univ,contDiffOn_univ] at H
  have Hc:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) (fun y:V=>(u ⋆[ContinuousLinearMap.mul ℝ ℂ,μ] g y) 0):=
    H.comp (contDiff_id.prodMk contDiff_const)
  have heq:(fun y:V=>(u ⋆[ContinuousLinearMap.mul ℝ ℂ,μ] g y) 0)=physicalCompactContraction μ u v:=by
    funext y
    unfold MeasureTheory.convolution physicalCompactContraction g
    simp only [zero_sub,neg_neg,ContinuousLinearMap.mul_apply]
    rfl
  rw [heq] at Hc
  refine ⟨Hc,?_⟩
  have hP:IsCompact (Prod.fst '' tsupport v):=hc.isCompact.image continuous_fst
  apply HasCompactSupport.of_support_subset_isCompact hP
  intro y hy
  by_contra hnot
  apply hy
  unfold physicalCompactContraction
  have H':∀z:W,v (y,z)=0:=by
    intro z
    by_contra hz
    exact hnot ⟨(y,z),subset_tsupport _ hz,rfl⟩
  simp_rw [H',mul_zero,integral_zero]

def physicalCompactContractionSchwartz (u:W→ℂ)(hu:LocallyIntegrable u μ)
    (v:V×W→ℂ)(hv:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) v)(hc:HasCompactSupport v):𝓢(V,ℂ):=
  (physical_compact_contraction_smooth μ u hu v hv hc).2.toSchwartzMap
    (physical_compact_contraction_smooth μ u hu v hv hc).1

theorem physical_compact_contraction_Schwartz_apply (u:W→ℂ)(hu:LocallyIntegrable u μ)
    (v:V×W→ℂ)(hv:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) v)(hc:HasCompactSupport v)(y:V):
    physicalCompactContractionSchwartz μ u hu v hv hc y=∫z,u z*v (y,z) ∂μ:=rfl

end NeutralFrohlichFock
