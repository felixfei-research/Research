import LondonActualNeutralLocalGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 20000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonAtomicMomentTail (r:ℝ):ℝ:= -4*londonHydrogenMomentPrimitive r

theorem actual_london_hydrogen_moment_tail (hDim:Module.finrank ℝ E=3){r:ℝ}(hr:0≤r):
    Integrable ((closedBall (0:E) r)ᶜ.indicator (fun x:E=>‖x‖^2*(londonHydrogenOrbital μ x)^2)) μ ∧
      (∫x:E,((closedBall (0:E) r)ᶜ.indicator (fun x:E=>‖x‖^2*(londonHydrogenOrbital μ x)^2)) x ∂μ)=londonAtomicMomentTail r:=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  let f:=fun t:ℝ=>t^2*Real.exp (-2*t)
  let F:ℝ→ℝ:=(Ioi r).indicator f
  have hV:0<londonHydrogenMass μ:=actual_london_hydrogen_mass_pos μ hDim
  have hRad: (∫t in Ioi r,t^4*Real.exp (-2*t))= -londonHydrogenMomentPrimitive r:=by
    have hD:∀t∈Ici r,HasDerivAt londonHydrogenMomentPrimitive (t^4*Real.exp (-2*t)) t:=fun t _=>actual_london_hydrogen_moment_derivative t
    have hP:∀t∈Ioi r,0≤t^4*Real.exp (-2*t):=by intro t _;positivity
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hD hP actual_london_hydrogen_moment_limit]
    ring
  have hEq:(closedBall (0:E) r)ᶜ.indicator (fun x:E=>‖x‖^2*(londonHydrogenOrbital μ x)^2)=
      fun x:E=>F ‖x‖*(londonHydrogenMass μ)⁻¹:=by
    funext x
    by_cases h:‖x‖≤r
    · have hx:x∈closedBall (0:E) r:=by simpa [mem_closedBall,dist_zero_right] using h
      rw [indicator_of_notMem (show x∉(closedBall (0:E) r)ᶜ by simpa using hx),show F ‖x‖=0 from indicator_of_notMem (show ‖x‖∉Ioi r by simpa using h) _,zero_mul]
    · have hx:x∈(closedBall (0:E) r)ᶜ:=by simpa [mem_closedBall,dist_zero_right] using h
      rw [indicator_of_mem hx,show F ‖x‖=f ‖x‖ from indicator_of_mem (show ‖x‖∈Ioi r from lt_of_not_ge h) _]
      unfold f londonHydrogenOrbital londonHydrogenRaw
      rw [div_pow,Real.sq_sqrt hV.le,pow_two (Real.exp _),←Real.exp_add,div_eq_mul_inv]
      rw [show -‖x‖+-‖x‖=(-2:ℝ)*‖x‖ by ring]
      ring
  refine ⟨((actual_london_hydrogen_physical_second_moment μ hDim).1).indicator measurableSet_closedBall.compl,?_⟩
  rw [hEq,integral_mul_const,integral_fun_norm_addHaar μ F,hDim]
  simp only [Nat.reduceSub,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat]
  have H:(fun t:ℝ=>t^2*F t)=(Ioi r).indicator (fun t:ℝ=>t^4*Real.exp (-2*t)):=by
    funext t
    by_cases ht:t∈Ioi r
    · rw [indicator_of_mem ht,show F t=f t from indicator_of_mem ht _];unfold f;ring
    · rw [indicator_of_notMem ht,show F t=0 from indicator_of_notMem ht _,mul_zero]
  rw [H,integral_indicator measurableSet_Ioi,Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hr),hRad]
  have hM:μ.real (ball (0:E) 1)≠0:=by intro he;unfold londonHydrogenMass at hV;rw [he] at hV;norm_num at hV
  unfold londonHydrogenMass londonAtomicMomentTail
  field_simp [hM]
  <;> ring

/-- Weighted L² convergence estimate for the actual zero-extended
Dirichlet ground wave. The finite-radius term is controlled by ordinary
L² distance, and the exterior is the exact hydrogen dipole tail. -/
theorem actual_london_neutral_weighted_difference (hDim:Module.finrank ℝ E=3)
    {ℓ:ℝ}(hℓ:0≤ℓ)(u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicDirichlet μ ℓ):
    MemLp (fun x:E=>(u.1 x-(londonAtomicGroundL2 μ hDim) x)•x) 2 μ ∧
    (∫x:E,‖x‖^2*(u.1 x-(londonAtomicGroundL2 μ hDim) x)^2 ∂μ) ≤
      ℓ^2*‖u.1-londonAtomicGroundL2 μ hDim‖^2+londonAtomicMomentTail ℓ:=by
  let g:=londonAtomicGroundL2 μ hDim
  let v:=u.1-g
  let B:=closedBall (0:E) ℓ
  let T:=Bᶜ.indicator (fun x:E=>‖x‖^2*(londonHydrogenOrbital μ x)^2)
  have hTi:Integrable T μ:=(actual_london_hydrogen_moment_tail μ hDim hℓ).1
  have hT:(∫x:E,T x ∂μ)=londonAtomicMomentTail ℓ:=(actual_london_hydrogen_moment_tail μ hDim hℓ).2
  have hZero:=actual_london_dirichlet_zero_exterior μ ℓ u hu
  have hMeas:AEStronglyMeasurable (fun x:E=>‖x‖^2*(u.1 x-g x)^2) μ:=
    (continuous_norm.pow 2).aestronglyMeasurable.mul (((Lp.memLp u.1).1.sub (Lp.memLp g).1).pow 2)
  have hPoint:∀ᵐx:E ∂μ,‖x‖^2*(u.1 x-g x)^2≤ℓ^2*(v x)^2+T x:=by
    filter_upwards [hZero,Lp.coeFn_sub u.1 g,(londonAtomicGroundMemLp μ hDim).coeFn_toLp] with x h0 hv hg
    change v x=u.1 x-g x at hv
    change g x=londonHydrogenOrbital μ x at hg
    by_cases hx:x∈B
    · have hNorm:‖x‖≤ℓ:=by simpa [B,mem_closedBall,dist_zero_right] using hx
      rw [←hv,show T x=0 from indicator_of_notMem (by simpa using hx) _,add_zero]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hNorm 2) (sq_nonneg _)
    · have hNorm:ℓ<‖x‖:=lt_of_not_ge (by simpa [B,mem_closedBall,dist_zero_right] using hx)
      rw [show T x=‖x‖^2*(londonHydrogenOrbital μ x)^2 from indicator_of_mem (show x∈Bᶜ from hx) _,h0 hNorm.le,hg]
      have H:ℓ^2*(v x)^2≥0:=by positivity
      nlinarith only [H]
  have hDomin:Integrable (fun x:E=>ℓ^2*(v x)^2+T x) μ:=((Lp.memLp v).integrable_sq.const_mul _).add hTi
  have hInt:Integrable (fun x:E=>‖x‖^2*(u.1 x-g x)^2) μ:=hDomin.mono' hMeas (by
    filter_upwards [hPoint] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hx)
  refine ⟨?_,?_⟩
  · apply (memLp_two_iff_integrable_sq_norm (((Lp.memLp u.1).1.sub (Lp.memLp g).1).smul continuous_id.aestronglyMeasurable)).2
    exact hInt.congr (Eventually.of_forall (fun x:E=>by change ‖x‖^2*(u.1 x-g x)^2=‖(u.1 x-g x)•x‖^2;rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs];ring))
  · have H:=integral_mono_ae hInt hDomin hPoint
    rw [integral_add ((Lp.memLp v).integrable_sq.const_mul _) hTi,integral_const_mul,london_atomic_norm_coe_sq μ v,hT] at H
    exact H

#print axioms actual_london_hydrogen_moment_tail
#print axioms actual_london_neutral_weighted_difference
end
end LondonLower
