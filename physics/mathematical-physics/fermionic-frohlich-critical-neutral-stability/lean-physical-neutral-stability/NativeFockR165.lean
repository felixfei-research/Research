import NativeFockR162
noncomputable section
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Metric Function Real
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
variable (μ:Measure X)[μ.IsAddHaarMeasure]
local instance :InnerProductSpace ℝ ℂ:=InnerProductSpace.rclikeToReal ℂ _

def physicalPartialFourier (f:X×V→ℂ)(z:X×V):ℂ:=𝓕 (fun y:V=>f (z.1,y)) z.2

theorem physical_partial_fourier_measurable (f:X×V→ℂ)(hf:Continuous f):
    StronglyMeasurable (physicalPartialFourier f):=by
  have H: (physicalPartialFourier f)=fun z:X×V=>∫y:V,
      Complex.exp (↑(-2*Real.pi*inner ℝ y z.2)*Complex.I) • f (z.1,y):=by
    funext z
    exact Real.fourierIntegral_eq' _ _
  rw [H]
  have hCont:Continuous (fun p:(X×V)×V=>Complex.exp (↑(-2*Real.pi*inner ℝ p.2 p.1.2)*Complex.I) • f (p.1.1,p.2)):=by
    apply Continuous.smul
    · fun_prop
    · exact hf.comp ((continuous_fst.fst).prodMk continuous_snd)
  exact hCont.stronglyMeasurable.integral_prod_right' (ν:=(volume:Measure V))

theorem physical_partial_slice_schwartz (f:X×V→ℂ)(hf:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) f)
    (hc:HasCompactSupport f)(x:X):
    ∃g:𝓢(V,ℂ),∀y,g y=f (x,y):=by
  let g:=fun y:V=>f (x,y)
  have hg:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) g:=hf.comp (contDiff_const.prodMk contDiff_id)
  have hK:IsCompact (Prod.snd '' tsupport f):=hc.isCompact.image continuous_snd
  have hgS:HasCompactSupport g:=by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro y hy
    exact ⟨(x,y),subset_tsupport _ hy,rfl⟩
  exact ⟨hgS.toSchwartzMap hg,fun _=>rfl⟩

theorem physical_partial_slice_integral (f:X×V→ℂ)(hf:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) f)
    (hc:HasCompactSupport f)(x:X):
    Integrable (fun y:V=>‖physicalPartialFourier f (x,y)‖^2) volume ∧
      (∫y:V,‖physicalPartialFourier f (x,y)‖^2)=(∫y:V,‖f (x,y)‖^2):=by
  obtain ⟨g,hg⟩:=physical_partial_slice_schwartz f hf hc x
  let G:=SchwartzMap.fourierTransformCLE ℂ g
  have hEq(y:V):physicalPartialFourier f (x,y)=G y:=by
    unfold physicalPartialFourier
    change 𝓕 (fun y=>f (x,y)) y=𝓕 (g:V→ℂ) y
    rw [show (fun y=>f (x,y))=(g:V→ℂ) from funext (fun y=>(hg y).symm)]
  simp_rw [hEq,←hg]
  exact ⟨(G.memLp 2).integrable_norm_pow (by norm_num),physical_schwartz_fourier_integral_sq g⟩

/-- The actual partial Fourier integral in the second argument preserves the
joint L² norm on smooth compactly supported scalar joint tests; the first
variable is untouched and the result is genuinely jointly measurable. -/
theorem physical_partial_fourier_L2 (f:X×V→ℂ)(hf:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) f)
    (hc:HasCompactSupport f):
    MemLp (physicalPartialFourier f) 2 (μ.prod volume) ∧
      (∫ z,‖physicalPartialFourier f z‖^2 ∂μ.prod volume)=(∫ z,‖f z‖^2 ∂μ.prod volume):=by
  let P:=physicalPartialFourier f
  letI : IsFiniteMeasureOnCompacts (μ.prod (volume:Measure V)):=Measure.prod.instIsFiniteMeasureOnCompacts _ _
  have hf2:MemLp f 2 (μ.prod volume):=hf.continuous.memLp_of_hasCompactSupport hc
  have hfi:Integrable (fun z=>‖f z‖^2) (μ.prod volume):=hf2.integrable_norm_pow (by norm_num)
  have hP:StronglyMeasurable P:=physical_partial_fourier_measurable f hf.continuous
  have hPs:StronglyMeasurable (fun z=>‖P z‖^2):=hP.norm.pow 2
  have hsi(x:X):Integrable (fun y:V=>‖P (x,y)‖^2) volume∧
      (∫y:V,‖P (x,y)‖^2)=(∫y:V,‖f (x,y)‖^2):=physical_partial_slice_integral f hf hc x
  have hi:Integrable (fun z=>‖P z‖^2) (μ.prod volume):=by
    apply (integrable_prod_iff hPs.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun x=>(hsi x).1),?_⟩
    have hA(x:X)(y:V):‖‖P (x,y)‖^2‖=‖P (x,y)‖^2:=Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [hA]
    simp_rw [show ∀x:X,(∫y:V,‖P (x,y)‖^2)=(∫y:V,‖f (x,y)‖^2) from fun x=>(hsi x).2]
    have H:= (integrable_prod_iff hfi.aestronglyMeasurable).mp hfi
    have hB(x:X)(y:V):‖‖f (x,y)‖^2‖=‖f (x,y)‖^2:=Real.norm_of_nonneg (sq_nonneg _)
    simpa only [hB] using H.2
  refine ⟨(memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable).mpr hi,?_⟩
  rw [integral_prod _ hi,integral_prod _ hfi]
  exact congrArg (fun F:X→ℝ=>∫x,F x ∂μ) (funext (fun x=>(hsi x).2))

end NeutralFrohlichFock
