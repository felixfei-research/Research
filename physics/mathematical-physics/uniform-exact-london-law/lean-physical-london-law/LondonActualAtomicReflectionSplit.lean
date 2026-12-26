import LondonActualLineReflection
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 9000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I]

def londonAtomicGradient (f:E→ℝ)(x:E):E:=(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)

lemma london_atomic_gradient_actual (f:E→ℝ)(hf:ContDiff ℝ 1 f):
    Continuous (londonAtomicGradient f) ∧ ∀x,HasFDerivAt f (innerSL ℝ (londonAtomicGradient f x)) x:=by
  refine ⟨(InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv le_rfl),?_⟩
  intro x
  have H:(innerSL ℝ (londonAtomicGradient f x))=fderiv ℝ f x:=by
    ext v;exact InnerProductSpace.toDual_symm_apply
  rw [H];exact (hf.differentiable (by norm_num) x).hasFDerivAt

lemma london_atomic_density_gradient (b:OrthonormalBasis I ℝ E)(f:E→ℝ)(hf:ContDiff ℝ 1 f)(x:E):
    londonAtomicFormDensity b f x=(1/2:ℝ)*(‖londonAtomicGradient f x‖^2+(1-2*‖x‖⁻¹)*(f x)^2):=by
  have hD:HasFDerivAt f (innerSL ℝ (londonAtomicGradient f x)) x:=(london_atomic_gradient_actual f hf).2 x
  unfold londonAtomicFormDensity
  rw [london_atomic_slope_parseval b f x hD.differentiableAt,hD.fderiv,innerSL_apply_norm]

lemma london_atomic_smooth_compact_integrable (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)(f:E→ℝ)(hf:ContDiff ℝ 1 f)
    {R:ℝ}(hR:0<R)(hSupp:∀x,R≤‖x‖→f x=0):
    Integrable (fun x:E=>(f x)^2) μ ∧ Integrable (londonAtomicFormDensity b f) μ:=by
  obtain ⟨hc,hD⟩:=london_atomic_gradient_actual f hf
  obtain ⟨hGS,_,_,_,_⟩:=actual_london_compact_test_gradient μ f (londonAtomicGradient f) hc hD hR hSupp
  have hV2:=actual_london_compact_scalar_integrable μ _ (hc.norm.pow 2) (fun x hx=>by rw [hGS x hx,norm_zero,zero_pow (by norm_num:2≠0)])
  have hF2:=actual_london_compact_scalar_integrable μ _ (hf.continuous.pow 2) (fun x hx=>by rw [hSupp x hx,zero_pow (by norm_num:2≠0)])
  have hCS:HasCompactSupport (fun x:E=>(f x)^2):=HasCompactSupport.intro (isCompact_closedBall (0:E) R) (fun x hx=>by
    have H: R≤‖x‖:=le_of_not_ge (by simpa [mem_closedBall,dist_zero_right] using hx)
    rw [hSupp x H,zero_pow (by norm_num:2≠0)])
  obtain ⟨B,_,hBd⟩:=london_continuous_compact_bound _ (hf.continuous.pow 2) hCS
  have H:=actual_london_shifted_coulomb_integrable μ hDim (fun x:E=>(f x)^2) (hf.continuous.pow 2) hBd (R:=R) (fun x hx=>by simp [hSupp x hx]) (0:E)
  have hPot:Integrable (fun x:E=>‖x‖⁻¹*(f x)^2) μ:=by simpa [londonCoulombKernel] using H
  have hFull:Integrable (fun x:E=>(1/2:ℝ)*(‖londonAtomicGradient f x‖^2+(f x)^2-2*(‖x‖⁻¹*(f x)^2))) μ:=((hV2.add hF2).sub (hPot.const_mul 2)).const_mul (1/2)
  refine ⟨hF2,?_⟩
  apply hFull.congr
  exact Eventually.of_forall (fun x=>by rw [london_atomic_density_gradient b f hf x];ring)

def londonReflectionPlus (u:E≃ₗᵢ[ℝ] E)(f:E→ℝ)(x:E):ℝ:=(f x+f (u x))/2
def londonReflectionMinus (u:E≃ₗᵢ[ℝ] E)(f:E→ℝ)(x:E):ℝ:=(f x-f (u x))/2

lemma london_reflection_smooth_support (u:E≃ₗᵢ[ℝ] E)(f:E→ℝ)(hf:ContDiff ℝ 1 f)
    {R:ℝ}(hSupp:∀x,R≤‖x‖→f x=0):
    ContDiff ℝ 1 (londonReflectionPlus u f) ∧ ContDiff ℝ 1 (londonReflectionMinus u f) ∧
    (∀x,R≤‖x‖→londonReflectionPlus u f x=0) ∧ (∀x,R≤‖x‖→londonReflectionMinus u f x=0):=by
  refine ⟨(hf.add (hf.comp u.contDiff)).div_const 2,(hf.sub (hf.comp u.contDiff)).div_const 2,?_,?_⟩
  · intro x hx;unfold londonReflectionPlus;rw [hSupp x hx,hSupp _ (by rwa [u.norm_map])];simp
  · intro x hx;unfold londonReflectionMinus;rw [hSupp x hx,hSupp _ (by rwa [u.norm_map])];simp

/-- Exact orthogonal even/odd reflection decomposition of the literal
Coulomb form and actual squared mass, for any isometric reflection.
No cancellation of pointwise cross-energy terms is assumed. -/
theorem actual_london_atomic_reflection_split
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)(u:E≃ₗᵢ[ℝ] E)
    (f:E→ℝ)(hf:ContDiff ℝ 1 f){R:ℝ}(hR:0<R)(hSupp:∀x,R≤‖x‖→f x=0):
    let fp:=londonReflectionPlus u f
    let fm:=londonReflectionMinus u f
    londonAtomicForm μ b fp+londonAtomicForm μ b fm=londonAtomicForm μ b f ∧
    (∫x:E,(fp x)^2 ∂μ)+(∫x:E,(fm x)^2 ∂μ)=∫x:E,(f x)^2 ∂μ:=by
  intro fp fm
  obtain ⟨hp,hm,hpS,hmS⟩:=london_reflection_smooth_support u f hf hSupp
  have hC:=london_atomic_smooth_compact_integrable μ hDim b f hf hR hSupp
  have hCP:=london_atomic_smooth_compact_integrable μ hDim b fp hp hR hpS
  have hCM:=london_atomic_smooth_compact_integrable μ hDim b fm hm hR hmS
  let V:=londonAtomicGradient f
  have hD:∀x,HasFDerivAt f (innerSL ℝ (V x)) x:=(london_atomic_gradient_actual f hf).2
  let U:=fun x:E=>u.symm (V (u x))
  have hComp:∀x,HasFDerivAt (fun z:E=>f (u z)) (innerSL ℝ (U x)) x:=by
    intro x
    have H:HasFDerivAt (fun z:E=>u z) u.toContinuousLinearEquiv.toContinuousLinearMap x:=u.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    convert (hD (u x)).comp x H using 1
    ext v
    change inner ℝ (u.symm (V (u x))) v=inner ℝ (V (u x)) (u v)
    rw [←u.inner_map_map (u.symm (V (u x))) v,u.apply_symm_apply]
  have hGradP:∀x,londonAtomicGradient fp x=(1/2:ℝ)•(V x+U x):=by
    intro x
    have HD:HasFDerivAt fp (innerSL ℝ ((1/2:ℝ)•(V x+U x))) x:=by
      convert ((hD x).add (hComp x)).mul_const (1/2:ℝ) using 1
      · funext z;unfold fp londonReflectionPlus;simp only [Pi.add_apply];ring
      · ext z;simp
    have H:=HD.unique ((london_atomic_gradient_actual fp hp).2 x)
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [←innerSL_apply_norm (𝕜:=ℝ),map_sub,←H,_root_.sub_self,norm_zero]
  have hGradM:∀x,londonAtomicGradient fm x=(1/2:ℝ)•(V x-U x):=by
    intro x
    have HD:HasFDerivAt fm (innerSL ℝ ((1/2:ℝ)•(V x-U x))) x:=by
      convert ((hD x).sub (hComp x)).mul_const (1/2:ℝ) using 1
      · funext z;unfold fm londonReflectionMinus;simp only [Pi.sub_apply];ring
      · ext z;simp
    have H:=HD.unique ((london_atomic_gradient_actual fm hm).2 x)
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [←innerSL_apply_norm (𝕜:=ℝ),map_sub,←H,_root_.sub_self,norm_zero]
  have hForm:∀x,londonAtomicFormDensity b fp x+londonAtomicFormDensity b fm x=
      (londonAtomicFormDensity b f x+londonAtomicFormDensity b f (u x))/2:=by
    intro x
    rw [london_atomic_density_gradient b fp hp,london_atomic_density_gradient b fm hm,london_atomic_density_gradient b f hf,london_atomic_density_gradient b f hf,hGradP,hGradM,u.norm_map]
    rw [norm_smul,norm_smul,mul_pow,mul_pow,norm_add_sq_real,norm_sub_sq_real]
    have hUN:‖U x‖=‖V (u x)‖:=u.symm.norm_map _
    rw [hUN]
    norm_num [fp,fm,londonReflectionPlus,londonReflectionMinus,V,Real.norm_eq_abs]
    ring
  have hMass:∀x,(fp x)^2+(fm x)^2=((f x)^2+(f (u x))^2)/2:=by intro x;unfold fp fm londonReflectionPlus londonReflectionMinus;ring
  let Q:=u.toHomeomorph.toMeasurableEquiv
  have hQ:MeasurePreserving Q μ μ:=london_orthogonal_haar_preserves μ u
  have hRotF:Integrable (fun x=>londonAtomicFormDensity b f (u x)) μ:=hQ.integrable_comp_of_integrable hC.2
  have hRotM:Integrable (fun x=>(f (u x))^2) μ:=hQ.integrable_comp_of_integrable hC.1
  have hRotFread:(∫x:E,londonAtomicFormDensity b f (u x) ∂μ)=∫x:E,londonAtomicFormDensity b f x ∂μ:=hQ.integral_comp' (londonAtomicFormDensity b f)
  have hRotMread:(∫x:E,(f (u x))^2 ∂μ)=∫x:E,(f x)^2 ∂μ:=hQ.integral_comp' (fun x:E=>(f x)^2)
  constructor
  · unfold londonAtomicForm
    rw [←integral_add hCP.2 hCM.2]
    simp_rw [hForm]
    rw [integral_div,integral_add hC.2 hRotF,hRotFread];ring
  · rw [←integral_add hCP.1 hCM.1]
    simp_rw [hMass]
    rw [integral_div,integral_add hC.1 hRotM,hRotMread];ring

#print axioms actual_london_atomic_reflection_split
end
end LondonLower
