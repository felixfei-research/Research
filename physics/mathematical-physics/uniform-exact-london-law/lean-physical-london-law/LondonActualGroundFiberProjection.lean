import LondonActualNeutralLocalGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 18000000
set_option linter.unusedSectionVars false
variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ:Measure X) [SigmaFinite μ] (ν:Measure Y) [SigmaFinite ν]

def londonFiberGroundCoeff (g:X→ℝ)(F:X×Y→ℝ)(z:Y):ℝ:=∫x:X,g x*F (x,z) ∂μ

def londonFiberGroundProj (g:X→ℝ)(F:X×Y→ℝ)(p:X×Y):ℝ:=g p.1*londonFiberGroundCoeff μ g F p.2

lemma london_real_l2_integral_cs_sq (g f:X→ℝ)(hg:MemLp g 2 μ)(hf:MemLp f 2 μ):
    (∫x:X,g x*f x ∂μ)^2≤(∫x:X,(g x)^2 ∂μ)*(∫x:X,(f x)^2 ∂μ):=by
  have h:=abs_real_inner_le_norm (hg.toLp g) (hf.toLp f)
  have H:=pow_le_pow_left₀ (abs_nonneg _) h 2
  have hE:⟪hg.toLp g,hf.toLp f⟫_ℝ=(∫x:X,g x*f x ∂μ):=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp,hf.coeFn_toLp] with x hx hy
    rw [hx,hy]
    simp [mul_comm]
  have hN(a:X→ℝ)(ha:MemLp a 2 μ):‖ha.toLp a‖^2=∫x:X,(a x)^2 ∂μ:=by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp] with x hx
    rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  rw [sq_abs,mul_pow,hE,hN g hg,hN f hf] at H
  exact H

/-- Actual contraction of a physical two-factor L² wave by a normalized
one-body orbital, and its scalar orthogonal projection. This works for
an arbitrary measure-space spectator with no formal occupation premise. -/
theorem actual_london_ground_fiber_projection (g:X→ℝ)(hgM:Measurable g)(hg:MemLp g 2 μ)(hNorm:(∫x:X,(g x)^2 ∂μ)=1)
    (F:X×Y→ℝ)(hFM:Measurable F)(hF:MemLp F 2 (μ.prod ν)):
    let c:=londonFiberGroundCoeff μ g F
    let P:=londonFiberGroundProj μ g F
    Measurable c ∧ MemLp c 2 ν ∧ MemLp P 2 (μ.prod ν) ∧
    (∫p:X×Y,(P p)^2 ∂μ.prod ν)=(∫z:Y,(c z)^2 ∂ν) ∧
    (∫p:X×Y,F p*P p ∂μ.prod ν)=(∫z:Y,(c z)^2 ∂ν) ∧
    (∫p:X×Y,(F p-P p)^2 ∂μ.prod ν)=(∫p:X×Y,(F p)^2 ∂μ.prod ν)-(∫z:Y,(c z)^2 ∂ν) ∧
    (∫z:Y,(c z)^2 ∂ν)≤(∫p:X×Y,(F p)^2 ∂μ.prod ν):=by
  intro c P
  have hc:Measurable c:=(((hgM.comp measurable_fst).mul hFM).stronglyMeasurable.integral_prod_left' (μ:=μ)).measurable
  have hFS:=hF.integrable_sq
  have hBound:∀ᵐz:Y ∂ν,(c z)^2≤∫x:X,(F (x,z))^2 ∂μ:=by
    filter_upwards [hFS.prod_left_ae] with z hz
    have hzM:Measurable (fun x:X=>F (x,z)):=hFM.comp (measurable_id.prodMk measurable_const)
    have hzLp:MemLp (fun x:X=>F (x,z)) 2 μ:=(memLp_two_iff_integrable_sq hzM.aestronglyMeasurable).2 hz
    have H:=london_real_l2_integral_cs_sq μ g (fun x:X=>F (x,z)) hg hzLp
    rw [hNorm,one_mul] at H
    exact H
  have hcI:Integrable (fun z:Y=>(c z)^2) ν:=hFS.integral_prod_right.mono' (hc.aestronglyMeasurable.pow 2) (by
    filter_upwards [hBound] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hz)
  have hcLp:MemLp c 2 ν:=(memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 hcI
  have hPLp:MemLp P 2 (μ.prod ν):=by
    apply (memLp_two_iff_integrable_sq ((hgM.comp measurable_fst).mul (hc.comp measurable_snd)).aestronglyMeasurable).2
    apply (hg.integrable_sq.mul_prod hcI).congr
    filter_upwards [] with p
    change (g p.1)^2*(c p.2)^2=(g p.1*c p.2)^2
    rw [mul_pow]
  have hP2:(∫p:X×Y,(P p)^2 ∂μ.prod ν)=(∫z:Y,(c z)^2 ∂ν):=by
    unfold P londonFiberGroundProj
    simp_rw [mul_pow]
    rw [integral_prod_mul (fun x:X=>(g x)^2) (fun z:Y=>(c z)^2),hNorm,one_mul]
  have hCrossI:Integrable (fun p:X×Y=>F p*P p) (μ.prod ν):=hF.integrable_mul hPLp
  have hCross:(∫p:X×Y,F p*P p ∂μ.prod ν)=(∫z:Y,(c z)^2 ∂ν):=by
    rw [integral_prod_symm _ hCrossI]
    apply integral_congr_ae
    filter_upwards [] with z
    have hEq:(fun x:X=>F (x,z)*P (x,z))=(fun x:X=>c z*(g x*F (x,z))):=by
      funext x
      unfold P londonFiberGroundProj c
      ring
    rw [hEq,integral_const_mul]
    unfold c londonFiberGroundCoeff
    ring
  have hDiff: (∫p:X×Y,(F p-P p)^2 ∂μ.prod ν)=(∫p:X×Y,(F p)^2 ∂μ.prod ν)-(∫z:Y,(c z)^2 ∂ν):=by
    have H:(fun p:X×Y=>(F p-P p)^2)=(fun p:X×Y=>(F p)^2-2*(F p*P p)+(P p)^2):=by funext p;ring
    rw [H]
    calc
      _=(∫p:X×Y,F p^2-2*(F p*P p) ∂μ.prod ν)+(∫p:X×Y,P p^2 ∂μ.prod ν):=integral_add (hFS.sub (hCrossI.const_mul 2)) hPLp.integrable_sq
      _=(∫p:X×Y,F p^2 ∂μ.prod ν)-(∫p:X×Y,2*(F p*P p) ∂μ.prod ν)+(∫p:X×Y,P p^2 ∂μ.prod ν):=by rw [integral_sub hFS (hCrossI.const_mul 2)]
      _=_:=by rw [integral_const_mul,hCross,hP2];ring
  have hC:=integral_mono_ae hcI hFS.integral_prod_right hBound
  rw [←integral_prod_symm _ hFS] at hC
  exact ⟨hc,hcLp,hPLp,hP2,hCross,hDiff,hC⟩

#print axioms actual_london_ground_fiber_projection
end
end LondonLower
