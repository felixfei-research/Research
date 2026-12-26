import LondonActualUniformLogcellNeutralC6
import LondonActualIonicCoreAdmissible
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 25000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]
variable {I:Type*}[Fintype I][DecidableEq I]

lemma london_many_compact_radius (F:(S→E)→ℝ)(hF:HasCompactSupport F):
    ∃T:ℝ,0<T ∧ ∀x i,T≤‖x i‖→F x=0:=by
  obtain ⟨B,hB⟩:=hF.isBounded.exists_norm_le
  refine ⟨max 1 (B+1),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x i hx
  by_contra h
  have H:=hB x (subset_tsupport F h)
  have H':‖x i‖≤‖x‖:=norm_le_pi_norm x i
  linarith only [H,H',hx,le_max_right (1:ℝ) (B+1)]

lemma london_atomic_slope_actual_fderiv (f:E→ℝ)(hf:ContDiff ℝ 1 f)(x v:E):
    londonAtomicSlope f x v=fderiv ℝ f x v:=by
  unfold londonAtomicSlope
  have H:HasDerivAt (fun t:ℝ=>x+t•v) v 0:=by
    simpa only [one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have HD:HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ)•v):=by simpa using ((hf.differentiable le_rfl) x).hasFDerivAt
  exact (HD.comp_hasDerivAt 0 H).deriv

lemma london_many_slice_smooth (F:(S→E)→ℝ)(hF:ContDiff ℝ 1 F)(i:S)(z:LondonExceptOne i→E):
    ContDiff ℝ 1 (fun t:E=>F ((londonSingleCoordinateSplit (X:=E) i).symm (t,z))):=by
  let e:=londonSingleCoordinateSplit (X:=E) i
  let x₀:=e.symm (0,z)
  have h0:e x₀=(0,z):=e.apply_symm_apply (0,z)
  have hUpd(t:E):e.symm (t,z)=Function.update x₀ i t:=by
    rw [←show (e x₀).2=z from congrArg Prod.snd h0]
    exact london_single_coordinate_split_symm_update (X:=E) i x₀ t
  change ContDiff ℝ 1 (fun t:E=>F (e.symm (t,z)))
  simp_rw [hUpd]
  exact hF.comp (london_site_update_contDiff x₀ i)

/-- The physical site partial gradient of a full C¹ wave is exactly
the gradient of its actual single-coordinate fiber. -/
lemma london_many_slice_gradient (F:(S→E)→ℝ)(hF:ContDiff ℝ 1 F)(i:S)(z:LondonExceptOne i→E)(t:E):
    londonAtomicGradient (fun u:E=>F ((londonSingleCoordinateSplit (X:=E) i).symm (u,z))) t=
      londonManyPartialGrad F i ((londonSingleCoordinateSplit (X:=E) i).symm (t,z)):=by
  let e:=londonSingleCoordinateSplit (X:=E) i
  let f:=fun u:E=>F (e.symm (u,z))
  have hf:ContDiff ℝ 1 f:=london_many_slice_smooth F hF i z
  have hSl(v:E):londonAtomicSlope f t v=londonSiteSlope F (e.symm (t,z)) i v:=by
    unfold londonAtomicSlope londonSiteSlope londonSiteLine f
    have H:(e.symm (t,z)) i=t:=congrArg Prod.fst (e.apply_symm_apply (t,z))
    have hR:(e (e.symm (t,z))).2=z:=congrArg Prod.snd (e.apply_symm_apply (t,z))
    congr 1
    funext a
    rw [H]
    have HH:=london_single_coordinate_split_symm_update (X:=E) i (e.symm (t,z)) (t+a•v)
    change e.symm (t+a•v,(e (e.symm (t,z))).2)=_ at HH
    rw [hR] at HH
    rw [HH]
  change londonAtomicGradient f t=londonManyPartialGrad F i (e.symm (t,z))
  apply (InnerProductSpace.toDual ℝ E).injective
  unfold londonAtomicGradient londonManyPartialGrad
  simp only [LinearIsometryEquiv.apply_symm_apply]
  ext v
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,←london_atomic_slope_actual_fderiv f hf,←london_site_slope_actual_fderiv F hF]
  exact hSl v

/-- Ground-transform square equals the actual kinetic plus Coulomb plus
one-half shift for an arbitrary compact C¹ many-body physical component.
Every spectator coordinate is held fixed during the true one-body
ground-transform identity, then integrated by measure-preserving Fubini. -/
theorem actual_london_many_literal_site_energy (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (F:(S→E)→ℝ)(hF:ContDiff ℝ 1 F)(hS:HasCompactSupport F)(i:S):
    (∫x:S→E,‖londonManyLiteralCov F i x‖^2 ∂londonManyMeasure μ S)=
      2*(∫x:S→E,londonOneBodySiteDensity b F x i ∂londonManyMeasure μ S):=by
  let ν:=londonManyMeasure μ S
  let A:=fun x:S→E=>‖londonManyLiteralCov F i x‖^2
  let B:=fun x:S→E=>londonOneBodySiteDensity b F x i
  have hA:Integrable A ν:=(london_many_literal_cov_memLp μ F hF hS i).norm.integrable_sq
  obtain ⟨T,hT,hSupp⟩:=london_many_compact_radius F hS
  have hAd:=actual_london_ionic_compact_core_admissible μ hDim b F hF hT.le hSupp
  have hB:Integrable B ν:=by
    have hK:Integrable (fun x:S→E=>∑j:I,(londonSiteSlope F x i (b j))^2) ν:=
      integrable_finset_sum Finset.univ (fun j _=>(hAd.2.1 i j).integrable_sq)
    have hV:Integrable (fun x:S→E=>(1-2*‖x i‖⁻¹)*(F x)^2) ν:=by
      apply (hAd.2.2 i).mono' ((show Measurable (fun x:S→E=>1-2*‖x i‖⁻¹) by measurability).aestronglyMeasurable.mul hAd.1.integrable_sq.1)
      filter_upwards [] with x
      change |(1-2*‖x i‖⁻¹)*(F x)^2|≤_
      rw [abs_mul,abs_of_nonneg (sq_nonneg (F x))]
    exact (hK.add hV).const_mul _
  let e:=londonSingleCoordinateSplit (X:=E) i
  let ν':=Measure.pi (fun _:LondonExceptOne i=>μ)
  have hE:MeasurePreserving e ν (μ.prod ν'):=london_single_coordinate_split_preserving μ i
  let A':=A ∘ e.symm
  let B':=B ∘ e.symm
  have hA':Integrable A' (μ.prod ν'):=(MeasurePreserving.symm e hE).integrable_comp_of_integrable hA
  have hB':Integrable B' (μ.prod ν'):=(MeasurePreserving.symm e hE).integrable_comp_of_integrable hB
  have hSlice(z:LondonExceptOne i→E):(∫t:E,A' (t,z) ∂μ)=2*(∫t:E,B' (t,z) ∂μ):=by
    let f:=fun t:E=>F (e.symm (t,z))
    have hf:ContDiff ℝ 1 f:=london_many_slice_smooth F hF i z
    have hCoord(t:E):(e.symm (t,z)) i=t:=congrArg Prod.fst (e.apply_symm_apply (t,z))
    have hFS(t:E)(ht:T≤‖t‖):f t=0:=hSupp _ i (by rwa [hCoord])
    have H:=actual_london_ground_exact_square μ hDim b f hf hT hFS
    have hARead:(fun t:E=>‖londonAtomicGradient f t+f t•londonGroundRadial t‖^2)=fun t:E=>A' (t,z):=by
      funext t
      change ‖londonAtomicGradient f t+f t•londonGroundRadial t‖^2=‖londonManyLiteralCov F i (e.symm (t,z))‖^2
      unfold londonManyLiteralCov londonManyRadial
      rw [hCoord t]
      have hG:=london_many_slice_gradient F hF i z t
      change londonAtomicGradient f t=londonManyPartialGrad F i (e.symm (t,z)) at hG
      rw [hG]
    have hBRead:londonAtomicFormDensity b f=(fun t:E=>B' (t,z)):=by
      funext t
      rw [london_atomic_density_gradient b f hf]
      change _=londonOneBodySiteDensity b F (e.symm (t,z)) i
      unfold londonOneBodySiteDensity
      have hG:=london_many_slice_gradient F hF i z t
      change londonAtomicGradient f t=londonManyPartialGrad F i (e.symm (t,z)) at hG
      have hSl(j:I):londonSiteSlope F (e.symm (t,z)) i (b j)=
          ⟪londonManyPartialGrad F i (e.symm (t,z)),b j⟫_ℝ:=by
        rw [london_site_slope_actual_fderiv F hF]
        unfold londonManyPartialGrad
        rw [InnerProductSpace.toDual_symm_apply]
        rfl
      simp_rw [hSl,hCoord t]
      rw [←hG]
      rw [b.sum_sq_inner_left]
    unfold londonAtomicForm at H
    rw [hARead,hBRead] at H
    exact H
  have hInt:(∫z:LondonExceptOne i→E,∫t:E,A' (t,z) ∂μ ∂ν')=
    ∫z:LondonExceptOne i→E,2*(∫t:E,B' (t,z) ∂μ) ∂ν':=by
    apply integral_congr_ae;exact Eventually.of_forall hSlice
  rw [integral_const_mul,←integral_prod_symm _ hA',←integral_prod_symm _ hB'] at hInt
  have hAR:(∫p:E×(LondonExceptOne i→E),A' p ∂μ.prod ν')=(∫x:S→E,A x ∂ν):=(MeasurePreserving.symm e hE).integral_comp' A
  have hBR:(∫p:E×(LondonExceptOne i→E),B' p ∂μ.prod ν')=(∫x:S→E,B x ∂ν):=(MeasurePreserving.symm e hE).integral_comp' B
  rw [hAR,hBR] at hInt
  exact hInt

#print axioms actual_london_many_literal_site_energy
end
end LondonLower
