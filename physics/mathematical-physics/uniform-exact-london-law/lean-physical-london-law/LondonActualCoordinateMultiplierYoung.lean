import LondonActualCoordinateGroundProjection
import LondonActualGroundCompression
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {S:Type*}[Fintype S][DecidableEq S]
variable {X:Type*}[MeasurableSpace X] (μ:Measure X) [SigmaFinite μ]

/-- Exact scalar compression of a genuine coordinate multiplication
operator in an arbitrary entangled real product-space L² wave. The
coordinate ground projector acts only on that coordinate; the
spectator-dependent contraction is not assumed constant. -/
theorem actual_london_coordinate_multiplier_compression (W:X→ℝ)(hW:Measurable W){a:ℝ}(ha:0≤a)
    (hBound:∀x,|W x|≤a)(g:X→ℝ)(hgM:Measurable g)(hg:MemLp g 2 μ)(hNorm:(∫x:X,(g x)^2 ∂μ)=1)
    (F:(S→X)→ℝ)(hFM:Measurable F)(hF:MemLp F 2 (Measure.pi (fun _:S=>μ)))(i:S):
    let P:=londonCoordinateGroundProj μ g F i
    let ν:=Measure.pi (fun _:S=>μ)
    (∫x:S→X,W (x i)*(P x)^2 ∂ν)=(∫t:X,W t*(g t)^2 ∂μ)*(∫x:S→X,(P x)^2 ∂ν):=by
  intro P ν
  let sp:=londonSingleCoordinateSplit (X:=X) i
  let ρ:=Measure.pi (fun _:LondonExceptOne i=>μ)
  have hsp:MeasurePreserving sp ν (μ.prod ρ):=london_single_coordinate_split_preserving μ i
  let G:=F ∘ sp.symm
  have hGM:Measurable G:=hFM.comp sp.symm.measurable
  have hG:MemLp G 2 (μ.prod ρ):=hF.comp_measurePreserving (MeasurePreserving.symm sp hsp)
  let Q:=londonFiberGroundProj μ g G
  let c:=londonFiberGroundCoeff μ g G
  have H:=actual_london_ground_fiber_projection μ ρ g hgM hg hNorm G hGM hG
  have hEq:P=Q ∘ sp:=by
    funext x
    unfold P londonCoordinateGroundProj Q londonFiberGroundProj londonFiberGroundCoeff G
    rw [Function.comp_apply]
    have h1:(sp x).1=x i:=rfl
    rw [h1]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    rw [Function.comp_apply,london_single_coordinate_split_symm_update (X:=X) i x t]
  have hPRead:(∫x:S→X,(P x)^2 ∂ν)=(∫z:LondonExceptOne i→X,(c z)^2 ∂ρ):=by
    rw [hEq]
    exact (hsp.integral_comp' (fun p=>(Q p)^2)).trans H.2.2.2.1
  have hWRead:(∫x:S→X,W (x i)*(P x)^2 ∂ν)=(∫p:X×(LondonExceptOne i→X),W p.1*(Q p)^2 ∂μ.prod ρ):=by
    rw [hEq]
    exact hsp.integral_comp' (fun p=>W p.1*(Q p)^2)
  rw [hWRead,hPRead]
  unfold Q londonFiberGroundProj
  simp_rw [mul_pow,←mul_assoc]
  exact integral_prod_mul (fun x:X=>W x*(g x)^2) (fun z:LondonExceptOne i→X=>(c z)^2)

/-- The rank-one coordinate excitation cost controls the genuine
multiplication energy of any entangled physical wave. Every term is
an actual marginal on the same product measure, without a supplied
fiber-energy or projection inequality. -/
theorem actual_london_coordinate_multiplier_young (W:X→ℝ)(hW:Measurable W){a β:ℝ}(ha:0≤a)(hβ:0<β)
    (hBound:∀x,|W x|≤a)(g:X→ℝ)(hgM:Measurable g)(hg:MemLp g 2 μ)(hNorm:(∫x:X,(g x)^2 ∂μ)=1)
    (F:(S→X)→ℝ)(hFM:Measurable F)(hF:MemLp F 2 (Measure.pi (fun _:S=>μ)))(i:S):
    let P:=londonCoordinateGroundProj μ g F i
    let ν:=Measure.pi (fun _:S=>μ)
    let d:=∫t:X,W t*(g t)^2 ∂μ
    Integrable (fun x:S→X=>W (x i)*(F x)^2) ν ∧
    -β*((∫x:S→X,(F x)^2 ∂ν)-(∫x:S→X,(P x)^2 ∂ν))-
      (|d|+9*a^2/(4*β))*(∫x:S→X,(F x)^2 ∂ν)≤∫x:S→X,W (x i)*(F x)^2 ∂ν:=by
  intro P ν d
  obtain ⟨hPM,hP,hCross,hLe⟩:=actual_london_coordinate_ground_projection μ g hgM hg hNorm F hFM hF i
  let Q:=fun x=>F x-P x
  have hQ:MemLp Q 2 ν:=hF.sub hP
  have hOrth:(∫x:S→X,⟪P x,Q x⟫_ℝ ∂ν)=0:=by
    have H:(fun x:S→X=>⟪P x,Q x⟫_ℝ)=(fun x=>F x*P x-P x*P x):=by
      funext x
      first | change P x*Q x=_ | change Q x*P x=_
      unfold Q;ring
    have hFI:Integrable (fun x:S→X=>F x*P x) ν:=hF.integrable_mul hP
    have hPI:Integrable (fun x:S→X=>P x*P x) ν:=hP.integrable_mul hP
    rw [H,integral_sub hFI hPI]
    simp_rw [←pow_two]
    linarith only [hCross]
  have hMass(H:(S→X)→ℝ):(londonMass ν H)^2=(∫x:S→X,(H x)^2 ∂ν):=by
    unfold londonMass
    rw [Real.sq_sqrt (integral_nonneg (fun x=>sq_nonneg _))]
    simp_rw [Real.norm_eq_abs,sq_abs]
  have hGround:(∫x:S→X,W (x i)*‖P x‖^2 ∂ν)=d*(londonMass ν P)^2:=by
    simp_rw [Real.norm_eq_abs,sq_abs]
    rw [hMass]
    exact actual_london_coordinate_multiplier_compression μ W hW ha hBound g hgM hg hNorm F hFM hF i
  have hFQ:(fun x:S→X=>P x+Q x)=F:=by funext x;unfold Q;ring
  have hSplit:=actual_london_orthogonal_split_mass ν P Q hP hQ hOrth
  rw [hFQ,hMass,hMass,hMass] at hSplit
  have hQRead:(∫x:S→X,(Q x)^2 ∂ν)=(∫x:S→X,(F x)^2 ∂ν)-(∫x:S→X,(P x)^2 ∂ν):=by linarith only [hSplit]
  have H:=actual_london_neutral_multiplication_young ν (fun x:S→X=>W (x i))
    (hW.comp (measurable_pi_apply i)).aestronglyMeasurable ha hβ
    (Filter.Eventually.of_forall (fun x=>hBound (x i))) P Q hP hQ hOrth hGround
  have H':(fun x:S→X=>W (x i)*‖P x+Q x‖^2)=(fun x=>W (x i)*(F x)^2):=by
    funext x
    rw [show P x+Q x=F x by unfold Q;ring,Real.norm_eq_abs,sq_abs]
  have H1:=H.1
  rw [H'] at H1
  have H2:=H.2
  rw [hFQ,hMass,hMass,hQRead,H'] at H2
  exact ⟨H1,H2⟩

#print axioms actual_london_coordinate_multiplier_compression
#print axioms actual_london_coordinate_multiplier_young
end
end LondonLower
