import LondonActualPhysicalGroupingMain
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonHydrogenRadialPrimitive (r:ℝ):ℝ:=-(r^2/2+r/2+1/4)*Real.exp (-2*r)

lemma actual_london_hydrogen_radial_derivative (r:ℝ):
    HasDerivAt londonHydrogenRadialPrimitive (r^2*Real.exp (-2*r)) r:=by
  have h1:=((hasDerivAt_id r).pow 2).div_const 2
  have h2:HasDerivAt (fun x:ℝ=>x/2) (1/2) r:=(hasDerivAt_id r).div_const 2
  have h3:HasDerivAt (fun x:ℝ=>-(x^2/2+x/2+1/4)) (-(2*r/2+1/2)) r:=by
    convert ((h1.add h2).add_const (1/4)).neg using 1 <;> simp <;> ring
  have h4:HasDerivAt (fun x:ℝ=>Real.exp (-2*x)) (-2*Real.exp (-2*r)) r:=by
    convert (Real.hasDerivAt_exp (-2*r)).comp r ((hasDerivAt_id r).const_mul (-2)) using 1 <;> simp [Function.comp_def] <;> ring
  convert h3.mul h4 using 1
  ring

lemma actual_london_hydrogen_radial_limit:Tendsto londonHydrogenRadialPrimitive atTop (𝓝 0):=by
  have hAt:Tendsto (fun r:ℝ=>2*r) atTop atTop:=(tendsto_const_mul_atTop_of_pos (by norm_num:0<(2:ℝ))).2 tendsto_id
  have H2: Tendsto (fun r:ℝ=>(2*r)^2*Real.exp (-(2*r))) atTop (𝓝 0):=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hAt
  have H1: Tendsto (fun r:ℝ=>(2*r)*Real.exp (-(2*r))) atTop (𝓝 0):=by simpa only [Function.comp_def,pow_one] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hAt
  have H0: Tendsto (fun r:ℝ=>Real.exp (-(2*r))) atTop (𝓝 0):=by simpa only [Function.comp_def,pow_zero,one_mul] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hAt
  have H:=(((H2.const_mul (1/8)).add (H1.const_mul (1/4))).add (H0.const_mul (1/4))).neg
  convert H using 1
  · funext r
    unfold londonHydrogenRadialPrimitive
    rw [show (-2:ℝ)*r=-(2*r) by ring]
    ring
  · norm_num

/-- Exact radial hydrogen mass primitive, from the actual nonnegative
one-dimensional derivative and its proven limit at infinity. -/
theorem actual_london_hydrogen_radial_tail (a:ℝ):
    IntegrableOn (fun r:ℝ=>r^2*Real.exp (-2*r)) (Ioi a) ∧
      (∫r in Ioi a,r^2*Real.exp (-2*r))=(a^2/2+a/2+1/4)*Real.exp (-2*a):=by
  have hD:∀r∈Ici a,HasDerivAt londonHydrogenRadialPrimitive (r^2*Real.exp (-2*r)) r:=fun r _=>actual_london_hydrogen_radial_derivative r
  have hP:∀r∈Ioi a,0≤r^2*Real.exp (-2*r):=by intro r _; positivity
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hD hP actual_london_hydrogen_radial_limit,
    by rw [integral_Ioi_of_hasDerivAt_of_nonneg' hD hP actual_london_hydrogen_radial_limit]; simp [londonHydrogenRadialPrimitive] <;> ring⟩

def londonHydrogenRaw (x:E):ℝ:=Real.exp (-‖x‖)

def londonHydrogenMass:ℝ:=3*μ.real (ball (0:E) 1)/4

def londonHydrogenOrbital (x:E):ℝ:=londonHydrogenRaw x / Real.sqrt (londonHydrogenMass μ)

include μ in
theorem actual_london_hydrogen_mass_pos (hDim:Module.finrank ℝ E=3):0<londonHydrogenMass μ:=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  have hV:0<μ.real (ball (0:E) 1):=ENNReal.toReal_pos
    ((isOpen_ball.measure_pos μ ⟨0,mem_ball_self zero_lt_one⟩).ne') measure_ball_lt_top.ne
  unfold londonHydrogenMass
  positivity

include μ in
/-- The actual 3D hydrogen exponential profile has mass
3 vol(B1)/4 and physical normalization 1/π at standard Lebesgue
normalization (vol(B1)=4π/3). No density input is assumed. -/
theorem actual_london_hydrogen_raw_mass (hDim:Module.finrank ℝ E=3):
    Integrable (fun x:E=>londonHydrogenRaw x^2) μ ∧
      (∫x:E,londonHydrogenRaw x^2 ∂μ)=londonHydrogenMass μ:=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  let f:=fun r:ℝ=>Real.exp (-2*r)
  have he:(fun x:E=>londonHydrogenRaw x^2)=(fun x:E=>f ‖x‖):=by
    funext x
    unfold londonHydrogenRaw f
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  rw [he]
  have hR:=actual_london_hydrogen_radial_tail 0
  constructor
  · rw [integrable_fun_norm_addHaar μ (f:=f),hDim]
    simpa [f,smul_eq_mul] using hR.1
  · rw [integral_fun_norm_addHaar μ f,hDim]
    simp only [Nat.reduceSub,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat]
    unfold f londonHydrogenMass
    rw [hR.2]
    norm_num
    ring

include μ in
theorem actual_london_hydrogen_normalized_density (hDim:Module.finrank ℝ E=3):
    Integrable (fun x:E=>(londonHydrogenOrbital μ x)^2) μ ∧
    (∫x:E,(londonHydrogenOrbital μ x)^2 ∂μ)=1 ∧
    (∀x:E,0<londonHydrogenOrbital μ x) ∧
    (∀x:E,londonHydrogenOrbital μ (-x)=londonHydrogenOrbital μ x):=by
  have hM:=actual_london_hydrogen_mass_pos μ hDim
  have hRaw:=actual_london_hydrogen_raw_mass μ hDim
  have he:(fun x:E=>(londonHydrogenOrbital μ x)^2)=fun x:E=>(londonHydrogenRaw x)^2*(londonHydrogenMass μ)⁻¹:=by
    funext x
    unfold londonHydrogenOrbital
    rw [div_pow,Real.sq_sqrt hM.le,div_eq_mul_inv]
  refine ⟨?_,?_,?_,?_⟩
  · rw [he]
    exact hRaw.1.mul_const _
  · rw [he,integral_mul_const,hRaw.2,mul_inv_cancel₀ hM.ne']
  · intro x; unfold londonHydrogenOrbital londonHydrogenRaw; positivity
  · intro x; simp [londonHydrogenOrbital,londonHydrogenRaw,norm_neg]

include μ in
/-- Exact mass outside a physical radius: normalized hydrogen tail
(2 a²+2a+1)e^(-2a). -/
theorem actual_london_hydrogen_normalized_spatial_tail (hDim:Module.finrank ℝ E=3)
    {a:ℝ}(ha:0≤a):
    Integrable ((Ioi a).indicator (fun r:ℝ=>Real.exp (-2*r)) ∘ (fun x:E=>‖x‖)) μ ∧
    (∫x:E,(Set.compl (closedBall (0:E) a)).indicator (fun x=>(londonHydrogenOrbital μ x)^2) x ∂μ)=
      (2*a^2+2*a+1)*Real.exp (-2*a):=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  let f:ℝ→ℝ:=(Ioi a).indicator (fun r:ℝ=>Real.exp (-2*r))
  have hEq:(fun r:ℝ=>r^2*f r)=(Ioi a).indicator (fun r=>r^2*Real.exp (-2*r)):=by
    funext r
    by_cases hr:r∈Ioi a
    · rw [show f r=Real.exp (-2*r) by exact indicator_of_mem hr _,indicator_of_mem hr]
    · rw [show f r=0 by exact indicator_of_notMem hr _,indicator_of_notMem hr,mul_zero]
  have hOne:=actual_london_hydrogen_radial_tail a
  have hR: (∫r in Ioi (0:ℝ),r^2*f r)=(a^2/2+a/2+1/4)*Real.exp (-2*a):=by
    rw [hEq,integral_indicator measurableSet_Ioi]
    rw [Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ha)]
    exact hOne.2
  have hM:=actual_london_hydrogen_mass_pos μ hDim
  have he:(Set.compl (closedBall (0:E) a)).indicator (fun x=>(londonHydrogenOrbital μ x)^2)=
      fun x:E=>f ‖x‖*(londonHydrogenMass μ)⁻¹:=by
    funext x
    change (closedBall (0:E) a)ᶜ.indicator (fun x=>(londonHydrogenOrbital μ x)^2) x=f ‖x‖*(londonHydrogenMass μ)⁻¹
    by_cases hx:x∈(closedBall (0:E) a)ᶜ
    · have hr:‖x‖∈Ioi a:=by simpa [mem_closedBall,dist_zero_right] using hx
      rw [indicator_of_mem hx,show f ‖x‖=Real.exp (-2*‖x‖) by exact indicator_of_mem hr _]
      unfold londonHydrogenOrbital londonHydrogenRaw
      rw [div_pow,Real.sq_sqrt hM.le,pow_two,←Real.exp_add,div_eq_mul_inv]
      congr 2
      ring
    · have hr:‖x‖∉Ioi a:=by simpa [mem_closedBall,dist_zero_right] using hx
      rw [indicator_of_notMem hx,show f ‖x‖=0 by exact indicator_of_notMem hr _,zero_mul]
  constructor
  · change Integrable (fun x:E=>f ‖x‖) μ
    rw [integrable_fun_norm_addHaar μ (f:=f),hDim]
    simp only [Nat.reduceSub,nsmul_eq_mul,smul_eq_mul]
    rw [hEq]
    exact ((integrable_indicator_iff measurableSet_Ioi).2 hOne.1).integrableOn
  · rw [he,integral_mul_const,integral_fun_norm_addHaar μ f,hDim]
    simp only [Nat.reduceSub,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat]
    rw [hR]
    have hV:μ.real (ball (0:E) 1)≠0:=by
      intro hh
      unfold londonHydrogenMass at hM
      rw [hh] at hM
      norm_num at hM
    unfold londonHydrogenMass
    field_simp [hV]
    <;> ring

#print axioms actual_london_hydrogen_radial_tail
#print axioms actual_london_hydrogen_raw_mass
#print axioms actual_london_hydrogen_normalized_density
#print axioms actual_london_hydrogen_normalized_spatial_tail
end
end LondonLower
