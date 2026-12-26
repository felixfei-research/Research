import LondonActualGroundFiberProjection
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 20000000
set_option linter.unusedSectionVars false
variable {X:Type*} [MeasurableSpace X] (μ:Measure X) [SigmaFinite μ]

def londonPairGroundProduct (g:X→ℝ)(p:X×X):ℝ:=g p.1*g p.2
def londonPairGroundCoeff (g:X→ℝ)(F:X×X→ℝ):ℝ:=∫p:X×X,londonPairGroundProduct g p*F p ∂μ.prod μ
def londonPairGroundRightCoeff (g:X→ℝ)(F:X×X→ℝ)(x:X):ℝ:=∫z:X,g z*F (x,z) ∂μ

lemma london_pair_ground_product_lp (g:X→ℝ)(hgM:Measurable g)(hg:MemLp g 2 μ)
    (hNorm:(∫x:X,(g x)^2 ∂μ)=1):
    MemLp (londonPairGroundProduct g) 2 (μ.prod μ) ∧ (∫p:X×X,(londonPairGroundProduct g p)^2 ∂μ.prod μ)=1:=by
  have hG:Integrable (fun p:X×X=>(londonPairGroundProduct g p)^2) (μ.prod μ):=by
    apply (hg.integrable_sq.mul_prod hg.integrable_sq).congr
    exact Eventually.of_forall (fun p=>by change (g p.1)^2*(g p.2)^2=(g p.1*g p.2)^2;rw [mul_pow])
  refine ⟨(memLp_two_iff_integrable_sq ((hgM.comp measurable_fst).mul (hgM.comp measurable_snd)).aestronglyMeasurable).2 hG,?_⟩
  unfold londonPairGroundProduct
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun x:X=>(g x)^2) (fun x:X=>(g x)^2),hNorm,mul_one]

/-- Double ground contraction is literally the two-coordinate weighted
integral; both orders agree by genuine Fubini. -/
theorem actual_london_pair_ground_coefficient (g:X→ℝ)(hgM:Measurable g)(hg:MemLp g 2 μ)
    (hNorm:(∫x:X,(g x)^2 ∂μ)=1)(F:X×X→ℝ)(hFM:Measurable F)(hF:MemLp F 2 (μ.prod μ)):
    let c:=londonFiberGroundCoeff μ g F
    let d:=londonPairGroundRightCoeff μ g F
    let a:=londonPairGroundCoeff μ g F
    (∫x:X,g x*c x ∂μ)=a ∧ (∫x:X,g x*d x ∂μ)=a:=by
  intro c d a
  have hG:=london_pair_ground_product_lp μ g hgM hg hNorm
  have hI:Integrable (fun p:X×X=>londonPairGroundProduct g p*F p) (μ.prod μ):=hG.1.integrable_mul hF
  constructor
  · unfold a londonPairGroundCoeff
    rw [integral_prod_symm _ hI]
    apply integral_congr_ae
    filter_upwards [] with z
    have H:(fun x:X=>londonPairGroundProduct g (x,z)*F (x,z))=(fun x:X=>g z*(g x*F (x,z))):=by
      funext x;unfold londonPairGroundProduct;ring
    rw [H,integral_const_mul]
    rfl
  · unfold a londonPairGroundCoeff
    rw [integral_prod _ hI]
    apply integral_congr_ae
    filter_upwards [] with x
    have H:(fun z:X=>londonPairGroundProduct g (x,z)*F (x,z))=(fun z:X=>g x*(g z*F (x,z))):=by
      funext z;unfold londonPairGroundProduct;ring
    rw [H,integral_const_mul]
    rfl

/-- The double-ground product projection deficit is at most the sum
of the two actual one-body excitation deficits. No separability
assumption on the physical two-electron wave is used. -/
theorem actual_london_pair_ground_deficit (g:X→ℝ)(hgM:Measurable g)(hg:MemLp g 2 μ)
    (hNorm:(∫x:X,(g x)^2 ∂μ)=1)(F:X×X→ℝ)(hFM:Measurable F)(hF:MemLp F 2 (μ.prod μ)):
    let c:=londonFiberGroundCoeff μ g F
    let d:=londonPairGroundRightCoeff μ g F
    let a:=londonPairGroundCoeff μ g F
    let mass:=∫p:X×X,(F p)^2 ∂μ.prod μ
    let q:=mass-a^2
    0≤q ∧ q≤mass ∧
      (∫p:X×X,(F p-a*londonPairGroundProduct g p)^2 ∂μ.prod μ)=q ∧
      q≤(mass-(∫x:X,(c x)^2 ∂μ))+(mass-(∫x:X,(d x)^2 ∂μ)):=by
  intro c d a mass q
  let S:X×X≃ᵐ X×X:=MeasurableEquiv.prodComm
  have hS:MeasurePreserving S (μ.prod μ) (μ.prod μ):=Measure.measurePreserving_swap
  let F':X×X→ℝ:=F ∘ S
  have hFM':Measurable F':=hFM.comp S.measurable
  have hF':MemLp F' 2 (μ.prod μ):=hF.comp_measurePreserving hS
  let P:=londonFiberGroundProj μ g F
  let f:=F-P
  have H:=actual_london_ground_fiber_projection μ μ g hgM hg hNorm F hFM hF
  have Hd:=actual_london_ground_fiber_projection μ μ g hgM hg hNorm F' hFM' hF'
  have hC:MemLp c 2 μ:=H.2.1
  have hd:MemLp d 2 μ:=Hd.2.1
  have hCM:Measurable c:=H.1
  have hdM:Measurable d:=Hd.1
  have hP:MemLp P 2 (μ.prod μ):=H.2.2.1
  have hPM:Measurable P:=(hgM.comp measurable_fst).mul (hCM.comp measurable_snd)
  have hf:MemLp f 2 (μ.prod μ):=hF.sub hP
  have hfM:Measurable f:=hFM.sub hPM
  let f':X×X→ℝ:=f ∘ S
  have hf':MemLp f' 2 (μ.prod μ):=hf.comp_measurePreserving hS
  have hfM':Measurable f':=hfM.comp S.measurable
  have HF:=actual_london_ground_fiber_projection μ μ g hgM hg hNorm f' hfM' hf'
  have hdEq:∀ᵐx:X ∂μ,londonFiberGroundCoeff μ g f' x=d x-a*g x:=by
    have HFsq:=hF.integrable_sq.prod_right_ae
    have hgc:Integrable (fun z:X=>g z*c z) μ:=hg.integrable_mul hC
    have hA:= (actual_london_pair_ground_coefficient μ g hgM hg hNorm F hFM hF).1
    filter_upwards [HFsq] with x hx
    have hxM:Measurable (fun z:X=>F (x,z)):=hFM.comp (measurable_const.prodMk measurable_id)
    have hxLp:MemLp (fun z:X=>F (x,z)) 2 μ:=(memLp_two_iff_integrable_sq hxM.aestronglyMeasurable).2 hx
    have hxI:Integrable (fun z:X=>g z*F (x,z)) μ:=hg.integrable_mul hxLp
    have hEq:(fun z:X=>g z*f' (z,x))=(fun z:X=>g z*F (x,z)-g x*(g z*c z)):=by
      funext z
      unfold f' f P londonFiberGroundProj c S
      change g z*(F (x,z)-g x*londonFiberGroundCoeff μ g F z)=_
      ring
    unfold londonFiberGroundCoeff
    rw [hEq,integral_sub hxI (hgc.const_mul (g x)),integral_const_mul,hA]
    unfold d londonPairGroundRightCoeff
    ring
  have hIcd:Integrable (fun x:X=>(d x-a*g x)^2) μ:=
    (hd.sub (hg.const_mul a)).integrable_sq
  have hCon: (∫x:X,(d x-a*g x)^2 ∂μ)≤mass-(∫x:X,(c x)^2 ∂μ):=by
    have Hc:=HF.2.2.2.2.2.2
    change (∫x:X,(londonFiberGroundCoeff μ g f' x)^2 ∂μ)≤(∫p:X×X,(f' p)^2 ∂μ.prod μ) at Hc
    have hL:(∫x:X,(londonFiberGroundCoeff μ g f' x)^2 ∂μ)=∫x:X,(d x-a*g x)^2 ∂μ:=by apply integral_congr_ae;filter_upwards [hdEq] with x hx;rw [hx]
    have hR:(∫p:X×X,(f' p)^2 ∂μ.prod μ)=mass-(∫x:X,(c x)^2 ∂μ):=by
      change (∫p:X×X,(f (S p))^2 ∂μ.prod μ)=_
      rw [hS.integral_comp' (fun p:X×X=>(f p)^2)]
      exact H.2.2.2.2.2.1
    rw [hL,hR] at Hc
    exact Hc
  have hDc:(∫x:X,(d x-a*g x)^2 ∂μ)=(∫x:X,(d x)^2 ∂μ)-a^2:=by
    have H0:(fun x:X=>(d x-a*g x)^2)=(fun x:X=>(d x)^2-2*a*(g x*d x)+a^2*(g x)^2):=by funext x;ring
    have hgd:Integrable (fun x:X=>g x*d x) μ:=hg.integrable_mul hd
    have hA: (∫x:X,g x*d x ∂μ)=a:=(actual_london_pair_ground_coefficient μ g hgM hg hNorm F hFM hF).2
    rw [H0]
    calc
      _=(∫x:X,d x^2-2*a*(g x*d x) ∂μ)+(∫x:X,a^2*g x^2 ∂μ):=
        integral_add (hd.integrable_sq.sub (hgd.const_mul (2*a))) (hg.integrable_sq.const_mul (a^2))
      _=(∫x:X,d x^2 ∂μ)-(∫x:X,2*a*(g x*d x) ∂μ)+(∫x:X,a^2*g x^2 ∂μ):=by rw [integral_sub hd.integrable_sq (hgd.const_mul (2*a))]
      _=_:=by rw [integral_const_mul,integral_const_mul,hA,hNorm];ring
  let G:=londonPairGroundProduct g
  have hG:=london_pair_ground_product_lp μ g hgM hg hNorm
  have hQ:(∫p:X×X,(F p-a*G p)^2 ∂μ.prod μ)=q:=by
    have hEq:(fun p:X×X=>(F p-a*G p)^2)=(fun p:X×X=>(F p)^2-2*a*(G p*F p)+a^2*(G p)^2):=by funext p;ring
    have hgf:Integrable (fun p:X×X=>G p*F p) (μ.prod μ):=hG.1.integrable_mul hF
    rw [hEq]
    calc
      _=(∫p:X×X,(F p)^2-2*a*(G p*F p) ∂μ.prod μ)+(∫p:X×X,a^2*(G p)^2 ∂μ.prod μ):=
        integral_add (hF.integrable_sq.sub (hgf.const_mul (2*a))) (hG.1.integrable_sq.const_mul (a^2))
      _=(∫p:X×X,(F p)^2 ∂μ.prod μ)-(∫p:X×X,2*a*(G p*F p) ∂μ.prod μ)+(∫p:X×X,a^2*(G p)^2 ∂μ.prod μ):=by
        rw [integral_sub hF.integrable_sq (hgf.const_mul (2*a))]
      _=_:=by
        rw [integral_const_mul,integral_const_mul,hG.2,show (∫p:X×X,G p*F p ∂μ.prod μ)=a from rfl]
        unfold q mass
        ring
  refine ⟨hQ ▸ integral_nonneg (fun _=>sq_nonneg _),by unfold q;linarith only [sq_nonneg a],hQ,?_⟩
  rw [hDc] at hCon
  unfold q
  linarith only [hCon]

/-- Equal-spin antisymmetry completely removes the overlap between the
two actual one-body ground projections, by the vanishing double
contraction, with no occupation-number postulate. -/
theorem actual_london_pair_ground_antisym_orthogonal (g:X→ℝ)(hgM:Measurable g)(hg:MemLp g 2 μ)
    (hNorm:(∫x:X,(g x)^2 ∂μ)=1)(F:X×X→ℝ)(hFM:Measurable F)(hF:MemLp F 2 (μ.prod μ))
    (hAnti:∀x z:X,F (z,x)= -F (x,z)):
    (∫p:X×X,londonFiberGroundProj μ g F p*(g p.2*londonPairGroundRightCoeff μ g F p.1) ∂μ.prod μ)=0:=by
  let c:=londonFiberGroundCoeff μ g F
  let d:=londonPairGroundRightCoeff μ g F
  let a:=londonPairGroundCoeff μ g F
  let S:X×X≃ᵐ X×X:=MeasurableEquiv.prodComm
  have hS:MeasurePreserving S (μ.prod μ) (μ.prod μ):=Measure.measurePreserving_swap
  have hA:=actual_london_pair_ground_coefficient μ g hgM hg hNorm F hFM hF
  have ha:a=0:=by
    have h:=hS.integral_comp' (fun p:X×X=>londonPairGroundProduct g p*F p)
    have H:(fun p:X×X=>londonPairGroundProduct g (S p)*F (S p))=-(fun p:X×X=>londonPairGroundProduct g p*F p):=by
      funext p
      change g p.2*g p.1*F (p.2,p.1)=-(g p.1*g p.2*F p)
      rw [hAnti]
      cases p;ring
    change (∫p:X×X,londonPairGroundProduct g (S p)*F (S p) ∂μ.prod μ)=a at h
    rw [H] at h
    change (∫p:X×X,-(londonPairGroundProduct g p*F p) ∂μ.prod μ)=a at h
    rw [integral_neg] at h
    change -a=a at h
    linarith
  calc
    _=∫p:X×X,(g p.1*d p.1)*(g p.2*c p.2) ∂μ.prod μ:=by
      apply integral_congr_ae
      filter_upwards [] with p
      unfold londonFiberGroundProj c d
      ring
    _=(∫x:X,g x*d x ∂μ)*(∫x:X,g x*c x ∂μ):=integral_prod_mul (fun x:X=>g x*d x) (fun x:X=>g x*c x)
    _=_:=by rw [hA.1,hA.2];change a*a=0;rw [ha,mul_zero]

#print axioms actual_london_pair_ground_deficit
#print axioms actual_london_pair_ground_antisym_orthogonal
end
end LondonLower
