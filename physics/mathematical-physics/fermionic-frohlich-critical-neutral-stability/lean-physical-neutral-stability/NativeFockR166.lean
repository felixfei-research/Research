import NativeFockR163
import NativeFockR165
noncomputable section
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable (X:Type*)[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
variable (V:Type*)[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
variable (μ:Measure X)[μ.IsAddHaarMeasure][μ.Regular]
local instance :InnerProductSpace ℝ ℂ:=InnerProductSpace.rclikeToReal ℂ _
local instance :Measure.IsAddHaarMeasure (μ.prod (volume:Measure V)):=Measure.prod.instIsAddHaarMeasure _ _
local instance :Measure.Regular (μ.prod (volume:Measure V)):=by infer_instance

def physicalCompactSchwartz:Submodule ℂ 𝓢(X×V,ℂ) where
  carrier:={f|HasCompactSupport (f:X×V→ℂ)}
  zero_mem':=by change HasCompactSupport (0:X×V→ℂ);exact HasCompactSupport.zero
  add_mem':=fun h1 h2=>h1.add h2
  smul_mem':=fun c f h=>h.smul_left

def physicalCompactToLp:physicalCompactSchwartz X V→L[ℂ]Lp ℂ 2 (μ.prod (volume:Measure V)):=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (μ.prod (volume:Measure V))).comp (physicalCompactSchwartz X V).subtypeL

theorem physical_compact_toLp_injective:Injective (physicalCompactToLp X V μ):=by
  intro a b h
  apply Subtype.ext
  exact SchwartzMap.injective_toLp 2 (μ.prod (volume:Measure V)) h

theorem physical_compact_toLp_dense:DenseRange (physicalCompactToLp X V μ):=by
  intro F
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let ν:=μ.prod (volume:Measure V)
  let δ:=(ε/3)^2
  have hd:0<δ:=sq_pos_of_pos (by positivity)
  have hF:MemLp (F:X×V→ℂ) (ENNReal.ofReal 2) ν:=by simpa using Lp.memLp F
  obtain ⟨g,hgS,hA,hg,hg2'⟩:=hF.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num:0<(2:ℝ)) hd
  have hg2:MemLp g 2 ν:=by simpa using hg2'
  obtain ⟨h,hh,hhS,hB⟩:=physical_compact_Cinf_L2_approx ν g hg hgS hd
  let G:=hg2.toLp g
  let S:𝓢(X×V,ℂ):=hhS.toSchwartzMap hh
  let T:physicalCompactSchwartz X V:=⟨S,hhS⟩
  have h1:‖F-G‖^2≤δ:=by
    rw [physical_complex_L2_norm_sub]
    have hEq:(∫x,‖F x-G x‖^2 ∂ν)=∫x,‖F x-g x‖^2 ∂ν:=by
      apply integral_congr_ae
      filter_upwards [hg2.coeFn_toLp] with x hx
      change G x=g x at hx
      rw [hx]
    rw [hEq]
    simpa only [Real.rpow_two] using hA
  have h2:‖G-S.toLp 2 ν‖^2≤δ:=by
    rw [physical_complex_L2_norm_sub]
    have hEq:(∫x,‖G x-S.toLp 2 ν x‖^2 ∂ν)=∫x,‖g x-h x‖^2 ∂ν:=by
      apply integral_congr_ae
      filter_upwards [hg2.coeFn_toLp,S.coeFn_toLp 2 ν] with x hx hy
      change G x=g x at hx
      change S.toLp 2 ν x=h x at hy
      rw [hx,hy]
    rw [hEq]
    exact hB
  have H1:‖F-G‖≤ε/3:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h1
  have H2:‖G-S.toLp 2 ν‖≤ε/3:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h2
  refine ⟨S.toLp 2 ν,⟨T,rfl⟩,?_⟩
  rw [dist_eq_norm]
  calc
    ‖F-S.toLp 2 ν‖=‖(F-G)+(G-S.toLp 2 ν)‖:=by congr 1;abel
    _≤‖F-G‖+‖G-S.toLp 2 ν‖:=norm_add_le _ _
    _<ε:=by linarith

variable {X V}
def physicalCompactPartial (f:physicalCompactSchwartz X V):Lp ℂ 2 (μ.prod (volume:Measure V)):=
  (physical_partial_fourier_L2 μ (f.1:X×V→ℂ) (f.1.smooth ⊤) f.2).1.toLp (physicalPartialFourier f.1)

theorem physical_compact_partial_ae (f:physicalCompactSchwartz X V):
    physicalCompactPartial μ f=ᵐ[μ.prod (volume:Measure V)]physicalPartialFourier f.1:=
  (physical_partial_fourier_L2 μ (f.1:X×V→ℂ) (f.1.smooth ⊤) f.2).1.coeFn_toLp

theorem physical_partial_add (f g:physicalCompactSchwartz X V)(z:X×V):
    physicalPartialFourier (f+g).1 z=physicalPartialFourier f.1 z+physicalPartialFourier g.1 z:=by
  have hf:=physical_partial_slice_schwartz (f.1:X×V→ℂ) (f.1.smooth ⊤) f.2 z.1
  have hg:=physical_partial_slice_schwartz (g.1:X×V→ℂ) (g.1.smooth ⊤) g.2 z.1
  obtain ⟨F,hF⟩:=hf
  obtain ⟨G,hG⟩:=hg
  have hf':(fun y:V=>f.1 (z.1,y))=(F:V→ℂ):=funext (fun y=>(hF y).symm)
  have hg':(fun y:V=>g.1 (z.1,y))=(G:V→ℂ):=funext (fun y=>(hG y).symm)
  unfold physicalPartialFourier
  change 𝓕 (fun y:V=>f.1 (z.1,y)+g.1 (z.1,y)) z.2=_
  rw [show (fun y:V=>f.1 (z.1,y)+g.1 (z.1,y))=((F+G:𝓢(V,ℂ)):V→ℂ) from funext (fun y=>by rw [←hF y,←hG y];rfl),hf',hg']
  exact congrArg (fun h:𝓢(V,ℂ)=>h z.2) ((SchwartzMap.fourierTransformCLE ℂ).map_add F G)

theorem physical_partial_smul (f:physicalCompactSchwartz X V)(c:ℂ)(z:X×V):
    physicalPartialFourier (c•f).1 z=c•physicalPartialFourier f.1 z:=by
  obtain ⟨F,hF⟩:=physical_partial_slice_schwartz (f.1:X×V→ℂ) (f.1.smooth ⊤) f.2 z.1
  have hf':(fun y:V=>f.1 (z.1,y))=(F:V→ℂ):=funext (fun y=>(hF y).symm)
  unfold physicalPartialFourier
  change 𝓕 (fun y:V=>c•f.1 (z.1,y)) z.2=_
  rw [show (fun y:V=>c•f.1 (z.1,y))=((c•F:𝓢(V,ℂ)):V→ℂ) from funext (fun y=>by rw [←hF y];rfl),hf']
  exact congrArg (fun h:𝓢(V,ℂ)=>h z.2) ((SchwartzMap.fourierTransformCLE ℂ).map_smul c F)

def physicalPartialCompactMap:physicalCompactSchwartz X V→ₗ[ℂ]Lp ℂ 2 (μ.prod (volume:Measure V)) where
  toFun:=physicalCompactPartial μ
  map_add':=by
    intro f g
    apply Lp.ext
    filter_upwards [physical_compact_partial_ae μ (f+g),physical_compact_partial_ae μ f,physical_compact_partial_ae μ g,
      Lp.coeFn_add (physicalCompactPartial μ f) (physicalCompactPartial μ g)] with z hfg hf hg hadd
    rw [hfg,hadd]
    change physicalPartialFourier (f+g).1 z=physicalCompactPartial μ f z+physicalCompactPartial μ g z
    rw [hf,hg,physical_partial_add]
  map_smul':=by
    intro c f
    apply Lp.ext
    filter_upwards [physical_compact_partial_ae μ (c•f),physical_compact_partial_ae μ f,Lp.coeFn_smul c (physicalCompactPartial μ f)] with z hcf hf hsmul
    change physicalCompactPartial μ (c•f) z=(c•physicalCompactPartial μ f) z
    rw [hcf,hsmul]
    change physicalPartialFourier (c•f).1 z=c•physicalCompactPartial μ f z
    rw [hf,physical_partial_smul]

theorem physical_partial_compact_norm (f:physicalCompactSchwartz X V):
    ‖physicalPartialCompactMap μ f‖=‖physicalCompactToLp X V μ f‖:=by
  let F:𝓢(X×V,ℂ):=f.1
  have H:=physical_partial_fourier_L2 μ (F:X×V→ℂ) (F.smooth ⊤) f.2
  have h1:‖physicalPartialCompactMap μ f‖^2=∫z,‖physicalPartialFourier F z‖^2 ∂μ.prod volume:=
    lp_sq_norm_actual_integral (physicalPartialFourier F) H.1
  have h2:‖physicalCompactToLp X V μ f‖^2=∫z,‖F z‖^2 ∂μ.prod volume:=
    lp_sq_norm_actual_integral (F:X×V→ℂ) (F.memLp 2 (μ.prod volume))
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans (H.2.trans h2.symm))

end NeutralFrohlichFock
