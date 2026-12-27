import LondonActualGlobalCoulombCoreBound
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
variable (μ:Measure E)[IsAddHaarMeasure μ]
variable {S I:Type*}[Fintype S][DecidableEq S][Fintype I][DecidableEq I]

/-- Infinitesimal, rather than merely bounded, physical Coulomb form
control. Scaling the literal hydrogen square identity closes the
semibounded form norm for any finite number of nuclei. -/
theorem actual_london_atomic_Coulomb_infinitesimal (hDim:finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f)(a:E){t:ℝ}(ht:0<t):
    (∫x,londonCoulombKernel x a*(f x)^2 ∂μ)≤
      (t/2)*(∑j:I,∫x,(fderiv ℝ f x (b j))^2 ∂μ)+(1/(2*t))*(∫x,(f x)^2 ∂μ) := by
  let g:=fun x:E=>f (t•x+a)
  have hg:ContDiff ℝ 1 g:=hf.comp ((contDiff_id.const_smul t).add contDiff_const)
  have hgS:HasCompactSupport g:=
    hS.comp_homeomorph ((Homeomorph.smulOfNeZero t ht.ne').trans (Homeomorph.addRight a))
  have h0:=actual_london_atomic_translated_Coulomb_bound μ hDim b g hg hgS 0
  have hScale (F:E→ℝ):(∫x:E,F (t•x+a) ∂μ)=(t^3)⁻¹*(∫x:E,F x ∂μ):=by
    have H:=Measure.integral_comp_smul_of_nonneg μ (fun x:E=>F (x+a)) t (hR:=ht.le)
    rw [hDim,smul_eq_mul,integral_add_right_eq_self] at H
    exact H
  have hMass:(∫x,g x^2 ∂μ)=(t^3)⁻¹*(∫x,f x^2 ∂μ):=hScale (fun x=>f x^2)
  have hDerivative(x:E)(j:I):
      fderiv ℝ g x (b j)=t*fderiv ℝ f (t•x+a) (b j):=by
    have H:=((hf.differentiable le_rfl) (t•x+a)).hasFDerivAt.comp x
      (((hasFDerivAt_id x).const_smul t).add_const a)
    have HH:=congrArg (fun L:E→L[ℝ]ℝ=>L (b j)) H.fderiv
    simpa [g,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] using HH
  have hK(j:I):(∫x,(fderiv ℝ g x (b j))^2 ∂μ)=t^2*(t^3)⁻¹*(∫x,(fderiv ℝ f x (b j))^2 ∂μ):=by
    simp_rw [hDerivative,mul_pow]
    rw [integral_const_mul,hScale (fun x=>(fderiv ℝ f x (b j))^2)]
    ring
  have hKernel(x:E):londonCoulombKernel x (0:E)=t*londonCoulombKernel (t•x+a) a:=by
    unfold londonCoulombKernel
    rw [sub_zero,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_inv_rev]
    field_simp [ht.ne']
  have hPot:(∫x,londonCoulombKernel x (0:E)*(g x)^2 ∂μ)=
      t*(t^3)⁻¹*(∫x,londonCoulombKernel x a*(f x)^2 ∂μ):=by
    simp_rw [hKernel,g,mul_assoc]
    rw [integral_const_mul,hScale (fun x=>londonCoulombKernel x a*(f x)^2)]
  rw [hMass,hPot] at h0
  simp_rw [hK,←Finset.mul_sum] at h0
  have hden:0<t*(t^3)⁻¹:=by positivity
  apply le_of_mul_le_mul_left _ hden
  calc
    _ ≤ ((t^2*(t^3)⁻¹)*(∑j:I,∫x,(fderiv ℝ f x (b j))^2 ∂μ)+(t^3)⁻¹*(∫x,f x^2 ∂μ))/2 := by
      simpa [mul_assoc] using h0
    _=_:=by field_simp [ht.ne'] <;> ring

theorem actual_london_moving_Coulomb_infinitesimal (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (F:(S→E)→ℝ)(hF:ContDiff ℝ 1 F)(hFS:HasCompactSupport F)(i:S)
    (c:(LondonExceptOne i→E)→E)(hc:Measurable c){a:ℝ}(ha:0<a):
    let sp:=londonSingleCoordinateSplit (X:=E) i
    let ν:=londonManyMeasure μ S
    let W:=fun q:S→E=>londonCoulombKernel (q i) (c (sp q).2)
    (∫q,W q*(F q)^2 ∂ν)≤
      (a/2)*(∑j:I,∫q,(fderiv ℝ F q (Pi.single i (b j)))^2 ∂ν)+(1/(2*a))*(∫q,(F q)^2 ∂ν):=by
  intro sp ν W
  let ρ:=londonManyMeasure μ (LondonExceptOne i)
  have hsp:MeasurePreserving sp ν (μ.prod ρ):=london_single_coordinate_split_preserving μ i
  let A:=fun q:S→E=>W q*(F q)^2
  let B:=fun q:S→E=>(a/2)*(∑j:I,(fderiv ℝ F q (Pi.single i (b j)))^2)+(1/(2*a))*(F q)^2
  have hA:Integrable A ν:=(actual_london_compact_coordinate_coulomb μ hDim F hF.continuous hFS i c hc).1
  have hF2:Integrable (fun q:S→E=>(F q)^2) ν:=
    (hF.continuous.memLp_of_hasCompactSupport hFS:MemLp F 2 ν).integrable_sq
  have hD2(j:I):Integrable (fun q:S→E=>(fderiv ℝ F q (Pi.single i (b j)))^2) ν:=
    (london_many_real_directional_memLp μ F hF hFS i (b j)).integrable_sq
  have hK:Integrable (fun q:S→E=>∑j:I,(fderiv ℝ F q (Pi.single i (b j)))^2) ν:=
    integrable_finset_sum _ (fun j _=>hD2 j)
  have hB:Integrable B ν:=(hK.const_mul _).add (hF2.const_mul _)
  let A':=A ∘ sp.symm
  let B':=B ∘ sp.symm
  have hA':Integrable A' (μ.prod ρ):=(MeasurePreserving.symm sp hsp).integrable_comp_of_integrable hA
  have hB':Integrable B' (μ.prod ρ):=(MeasurePreserving.symm sp hsp).integrable_comp_of_integrable hB
  obtain ⟨T,hT,hSupp⟩:=london_many_compact_radius F hFS
  have hSlice(z:LondonExceptOne i→E):(∫t:E,A' (t,z) ∂μ)≤∫t:E,B' (t,z) ∂μ:=by
    let f:=fun t:E=>F (sp.symm (t,z))
    have hf:ContDiff ℝ 1 f:=london_many_slice_smooth F hF i z
    have Hcoord(t:E):(sp.symm (t,z)) i=t:=congrArg Prod.fst (sp.apply_symm_apply (t,z))
    have hfs:HasCompactSupport f:=HasCompactSupport.intro (isCompact_closedBall (0:E) T) (fun t ht=>hSupp _ i (by
      rw [Hcoord];exact le_of_not_ge (by simpa [mem_closedBall,dist_zero_right] using ht)))
    have H:=actual_london_atomic_Coulomb_infinitesimal μ hDim b f hf hfs (c z) ha
    have hAE:∀t:E,A' (t,z)=londonCoulombKernel t (c z)*(f t)^2:=by
      intro t
      change londonCoulombKernel ((sp.symm (t,z)) i) (c (sp (sp.symm (t,z))).2)*(F (sp.symm (t,z)))^2=londonCoulombKernel t (c z)*(f t)^2
      rw [sp.apply_symm_apply,Hcoord]
    have hDer(t:E)(j:I):fderiv ℝ f t (b j)=fderiv ℝ F (sp.symm (t,z)) (Pi.single i (b j)):=by
      have hG:=london_many_slice_gradient F hF i z t
      change londonAtomicGradient f t=londonManyPartialGrad F i (sp.symm (t,z)) at hG
      have hh:=congrArg (fun x:E=>⟪x,b j⟫_ℝ) hG
      unfold londonAtomicGradient londonManyPartialGrad at hh
      simp only [InnerProductSpace.toDual_symm_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply] at hh
      exact hh
    have hBRead:(fun t:E=>B' (t,z))=(fun t:E=>(a/2)*(∑j:I,(fderiv ℝ f t (b j))^2)+(1/(2*a))*(f t)^2):=by
      funext t
      change (a/2)*(∑j:I,(fderiv ℝ F (sp.symm (t,z)) (Pi.single i (b j)))^2)+(1/(2*a))*(f t)^2=(a/2)*(∑j:I,(fderiv ℝ f t (b j))^2)+(1/(2*a))*(f t)^2
      simp_rw [hDer]
    simp_rw [hAE,hBRead]
    have hD(j:I):Integrable (fun t:E=>(fderiv ℝ f t (b j))^2) μ:=by
      have HD:=london_directional_fderiv_compact f hf hfs (b j)
      exact (HD.1.memLp_of_hasCompactSupport HD.2:MemLp _ 2 μ).integrable_sq
    have hf2:Integrable (fun t:E=>(f t)^2) μ:=(hf.continuous.memLp_of_hasCompactSupport hfs:MemLp f 2 μ).integrable_sq
    rw [integral_add ((integrable_finset_sum _ (fun j _=>hD j)).const_mul _) (hf2.const_mul _),integral_const_mul,integral_const_mul,integral_finset_sum _ (fun j _=>hD j)]
    exact H
  have H0:(∫z,∫t:E,A' (t,z) ∂μ ∂ρ)≤∫z,∫t:E,B' (t,z) ∂μ ∂ρ:=
    integral_mono hA'.integral_prod_right hB'.integral_prod_right hSlice
  rw [←integral_prod_symm _ hA',←integral_prod_symm _ hB'] at H0
  have hAR:(∫p:E×(LondonExceptOne i→E),A' p ∂μ.prod ρ)=∫q:S→E,A q ∂ν:=
    (MeasurePreserving.symm sp hsp).integral_comp' A
  have hBR:(∫p:E×(LondonExceptOne i→E),B' p ∂μ.prod ρ)=∫q:S→E,B q ∂ν:=
    (MeasurePreserving.symm sp hsp).integral_comp' B
  rw [hAR,hBR] at H0
  unfold B at H0
  rw [integral_add (hK.const_mul _) (hF2.const_mul _),integral_const_mul,integral_const_mul,integral_finset_sum _ (fun j _=>hD2 j)] at H0
  exact H0

#print axioms actual_london_atomic_Coulomb_infinitesimal
#print axioms actual_london_moving_Coulomb_infinitesimal
end
end LondonLower
