import LondonActualPhysicalDefectCoupling

namespace LondonLower
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {α:Type*} [MeasurableSpace α] (μ:Measure α)
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def londonMass (p:α→H):ℝ:=Real.sqrt (∫x,‖p x‖^2 ∂μ)

theorem actual_london_mass_square (p:α→H):
    (londonMass μ p)^2=∫x,‖p x‖^2 ∂μ:=
  Real.sq_sqrt (integral_nonneg (fun x=>sq_nonneg _))

/-- Literal L² product bound for Hilbert-valued position-dependent
vectors, via scalar nonnegative norm functions. -/
theorem actual_london_norm_product_bound (p q:α→H)(hp:MemLp p 2 μ)(hq:MemLp q 2 μ):
    Integrable (fun x=>‖p x‖*‖q x‖) μ ∧
    (∫x,‖p x‖*‖q x‖ ∂μ)≤londonMass μ p*londonMass μ q := by
  refine ⟨hp.norm.integrable_mul hq.norm,?_⟩
  have h:=actual_london_integral_square_CS μ (fun x=>‖p x‖) (fun x=>‖q x‖) hp.norm hq.norm
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun x=>sq_nonneg ‖p x‖)),
    Real.sq_sqrt (integral_nonneg (fun x=>sq_nonneg ‖q x‖))]
  exact h

/-- Actual weighted inner expectation and its absolute bound under
a real bounded multiplication potential. -/
theorem actual_london_weighted_inner_bound (W:α→ℝ)(hW:AEStronglyMeasurable W μ)
    {a:ℝ}(ha:0≤a)(hBound:∀ᵐx ∂μ,|W x|≤a)
    (p q:α→H)(hp:MemLp p 2 μ)(hq:MemLp q 2 μ):
    Integrable (fun x=>W x*inner ℝ (p x) (q x)) μ ∧
    |∫x,W x*inner ℝ (p x) (q x) ∂μ|≤a*londonMass μ p*londonMass μ q := by
  obtain ⟨hI,hB⟩:=actual_london_norm_product_bound μ p q hp hq
  have hM:Integrable (fun x=>a*(‖p x‖*‖q x‖)) μ:=hI.const_mul _
  have hPoint:∀ᵐx ∂μ,‖W x*inner ℝ (p x) (q x)‖≤a*(‖p x‖*‖q x‖):=by
    filter_upwards [hBound] with x hx
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul hx (norm_inner_le_norm _ _) (norm_nonneg _) ha
  have hF:Integrable (fun x=>W x*inner ℝ (p x) (q x)) μ:=
    hM.mono' (hW.mul (hp.1.inner hq.1)) hPoint
  have H1:=integral_mono_ae hF.norm hM hPoint
  have H2:=norm_integral_le_integral_norm (f:=fun x=>W x*inner ℝ (p x) (q x)) (μ:=μ)
  rw [integral_const_mul] at H1
  rw [Real.norm_eq_abs] at H2
  exact ⟨hF,(H2.trans H1).trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hB ha)⟩

/-- Actual Pythagoras mass for integrated orthogonal local ground/excited
parts; only their actual Hilbert orthogonality is supplied. -/
theorem actual_london_orthogonal_split_mass (p q:α→H)(hp:MemLp p 2 μ)(hq:MemLp q 2 μ)
    (hOrth:(∫x,inner ℝ (p x) (q x) ∂μ)=0):
    (londonMass μ (fun x=>p x+q x))^2=(londonMass μ p)^2+(londonMass μ q)^2 := by
  simp only [actual_london_mass_square]
  have hP:=hp.norm.integrable_sq
  have hQ:=hq.norm.integrable_sq
  have hC:Integrable (fun x=>inner ℝ (p x) (q x)) μ:=by
    simpa using (actual_london_weighted_inner_bound μ (fun _=>1) aestronglyMeasurable_const
      (by norm_num:0≤(1:ℝ)) (Filter.Eventually.of_forall (fun _=>by norm_num)) p q hp hq).1
  simp_rw [norm_add_sq_real]
  have hC2:Integrable (fun x=>2*inner ℝ (p x) (q x)) μ:=hC.const_mul (2:ℝ)
  have HA:(∫x,‖p x‖^2+2*inner ℝ (p x) (q x)+‖q x‖^2 ∂μ)=
    (∫x,‖p x‖^2+2*inner ℝ (p x) (q x) ∂μ)+(∫x,‖q x‖^2 ∂μ):=
    integral_add (hP.add hC2) hQ
  have HB:(∫x,‖p x‖^2+2*inner ℝ (p x) (q x) ∂μ)=
    (∫x,‖p x‖^2 ∂μ)+(∫x,2*inner ℝ (p x) (q x) ∂μ):=integral_add hP hC2
  rw [HA,HB,integral_const_mul,hOrth]
  ring

/-- The actual integrated neutral potential lower estimate. Ground
compression is the displayed scalar expectation identity; no mixed
or excited estimate or operator lower bound is assumed. -/
theorem actual_london_neutral_multiplication_young (W:α→ℝ)(hW:AEStronglyMeasurable W μ)
    {a β d:ℝ}(ha:0≤a)(hβ:0<β)(hBound:∀ᵐx ∂μ,|W x|≤a)
    (p q:α→H)(hp:MemLp p 2 μ)(hq:MemLp q 2 μ)
    (hOrth:(∫x,inner ℝ (p x) (q x) ∂μ)=0)
    (hGround:(∫x,W x*‖p x‖^2 ∂μ)=d*(londonMass μ p)^2):
    Integrable (fun x=>W x*‖p x+q x‖^2) μ ∧
    -β*(londonMass μ q)^2-(|d|+9*a^2/(4*β))*(londonMass μ (fun x=>p x+q x))^2≤
      ∫x,W x*‖p x+q x‖^2 ∂μ := by
  let mass:=londonMass μ (fun x=>p x+q x)
  let mP:=londonMass μ p
  let mQ:=londonMass μ q
  have hm:0≤mass:=Real.sqrt_nonneg _
  have hP:0≤mP:=Real.sqrt_nonneg _
  have hQ:0≤mQ:=Real.sqrt_nonneg _
  have hSplit:=actual_london_orthogonal_split_mass μ p q hp hq hOrth
  change mass^2=mP^2+mQ^2 at hSplit
  have hPm:mP≤mass:=by
    apply le_of_sq_le_sq _ hm
    nlinarith only [hSplit,sq_nonneg mQ]
  have hQm:mQ≤mass:=by
    apply le_of_sq_le_sq _ hm
    nlinarith only [hSplit,sq_nonneg mP]
  obtain ⟨hpp,_⟩:=actual_london_weighted_inner_bound μ W hW ha hBound p p hp hp
  obtain ⟨hpq,hCross⟩:=actual_london_weighted_inner_bound μ W hW ha hBound p q hp hq
  obtain ⟨hqq,hExc⟩:=actual_london_weighted_inner_bound μ W hW ha hBound q q hq hq
  simp only [real_inner_self_eq_norm_sq] at hpp hqq hExc
  let V:=fun x=>W x*‖p x+q x‖^2
  let Vp:=fun x=>W x*‖p x‖^2
  let Vc:=fun x=>W x*inner ℝ (p x) (q x)
  let Vq:=fun x=>W x*‖q x‖^2
  have hEq:V=fun x=>Vp x+2*Vc x+Vq x:=by
    funext x
    unfold V Vp Vc Vq
    rw [norm_add_sq_real]
    ring
  have hVI:Integrable V μ:=by
    rw [hEq]
    exact (hpp.add (hpq.const_mul _)).add hqq
  have hInt:(∫x,V x ∂μ)=d*mP^2+2*(∫x,Vc x ∂μ)+(∫x,Vq x ∂μ):=by
    have hc2:Integrable (fun x=>2*Vc x) μ:=hpq.const_mul (2:ℝ)
    have hpp':Integrable Vp μ:=hpp
    have hqq':Integrable Vq μ:=hqq
    have HA:(∫x,Vp x+2*Vc x+Vq x ∂μ)=(∫x,Vp x+2*Vc x ∂μ)+(∫x,Vq x ∂μ):=
      integral_add (hpp'.add hc2) hqq'
    have HB:(∫x,Vp x+2*Vc x ∂μ)=(∫x,Vp x ∂μ)+(∫x,2*Vc x ∂μ):=integral_add hpp' hc2
    rw [hEq,HA,HB,integral_const_mul]
    change (∫x,W x*‖p x‖^2 ∂μ)+2*(∫x,Vc x ∂μ)+(∫x,Vq x ∂μ)=_
    rw [hGround]
  have h1:-(|d| * mass^2)≤d*mP^2:=by
    have HH:=mul_le_mul_of_nonneg_right (neg_abs_le d) (sq_nonneg mP)
    have HH2:=mul_le_mul_of_nonneg_left ((sq_le_sq₀ hP hm).2 hPm) (abs_nonneg d)
    nlinarith only [HH,HH2]
  have h2:-(a*mQ*mass)≤∫x,Vc x ∂μ:=by
    change |∫x,Vc x ∂μ|≤a*mP*mQ at hCross
    have HH:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPm ha) hQ
    have HH2:=neg_abs_le (∫x,Vc x ∂μ)
    nlinarith only [HH,HH2,hCross]
  have h3:-(a*mQ*mass)≤∫x,Vq x ∂μ:=by
    change |∫x,Vq x ∂μ|≤a*mQ*mQ at hExc
    have HH:=mul_le_mul_of_nonneg_left hQm (mul_nonneg ha hQ)
    have HH2:=neg_abs_le (∫x,Vq x ∂μ)
    nlinarith only [HH,HH2,hExc]
  have hL:-|d| * mass^2-3*a*mQ*mass≤∫x,V x ∂μ:=by
    rw [hInt]
    linarith only [h1,h2,h3]
  exact ⟨hVI,actual_defect_neutral_young hβ ha hQ hm hL⟩

#print axioms actual_london_mass_square
#print axioms actual_london_norm_product_bound
#print axioms actual_london_weighted_inner_bound
#print axioms actual_london_orthogonal_split_mass
#print axioms actual_london_neutral_multiplication_young
end
end LondonLower
