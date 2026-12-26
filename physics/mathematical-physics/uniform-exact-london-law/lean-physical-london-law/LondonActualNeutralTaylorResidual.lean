import LondonActualLocalGroundNewton
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonNeutralTaylorResidual (a:E)(L R:ℝ)(p:E×E):ℝ:=
  if ‖p.1‖≤L ∧ ‖p.2‖≤R then
    londonNeutralPairPotential a p.1 p.2-(‖a‖^3)⁻¹*londonDipoleAngular (‖a‖⁻¹•a) p.1 p.2 else 0

def londonNeutralTaylorBound (a:E)(L R:ℝ):ℝ:=
  384*L*R*(L+R)*(‖a‖^4)⁻¹

lemma london_neutral_taylor_measurable (a:E)(L R:ℝ):Measurable (londonNeutralTaylorResidual a L R):=by
  unfold londonNeutralTaylorResidual
  apply Measurable.ite
  · exact (measurableSet_le (measurable_norm.comp measurable_fst) measurable_const).inter
      (measurableSet_le (measurable_norm.comp measurable_snd) measurable_const)
  · have hV:Measurable (fun p:E×E=>londonNeutralPairPotential a p.1 p.2):=by
      unfold londonNeutralPairPotential
      measurability
    have hD:Continuous (fun p:E×E=>londonDipoleAngular (‖a‖⁻¹•a) p.1 p.2):=by
      unfold londonDipoleAngular
      fun_prop
    exact hV.sub (measurable_const.mul hD.measurable)
  · exact measurable_const

/-- Literal full Coulomb Taylor residual on both physical cells has
the exact summable r^-4 bound and zero outside the local supports. -/
theorem actual_london_neutral_taylor_bound (a:E)(ha:0<‖a‖){L R:ℝ}(hL:0≤L)(hR:0≤R)
    (hLs:L≤‖a‖/10)(hRs:R≤‖a‖/10)(p:E×E):
    |londonNeutralTaylorResidual a L R p|≤londonNeutralTaylorBound a L R:=by
  unfold londonNeutralTaylorResidual
  split
  · rename_i H
    have A:=actual_london_neutral_dipole_expansion a p.1 p.2 ha (H.1.trans hLs) (H.2.trans hRs)
    refine A.trans ?_
    unfold londonNeutralTaylorBound
    gcongr <;> first | exact H.1 | exact H.2 | exact add_le_add H.1 H.2
  · rw [abs_zero]
    unfold londonNeutralTaylorBound
    positivity

lemma london_neutral_taylor_swap (a:E)(L R:ℝ)(p:E×E):
    londonNeutralTaylorResidual (-a) R L (p.2,p.1)=londonNeutralTaylorResidual a L R p:=by
  unfold londonNeutralTaylorResidual
  simp only [norm_neg,Prod.fst,Prod.snd]
  by_cases h:‖p.1‖≤L ∧ ‖p.2‖≤R
  · rw [if_pos h,if_pos ⟨h.2,h.1⟩,←london_neutral_pair_swap a]
    unfold londonDipoleAngular
    simp only [smul_neg,inner_neg_left,neg_mul,neg_neg]
    rw [real_inner_comm p.1 p.2]
    ring
  · rw [if_neg h,if_neg (fun H=>h ⟨H.2,H.1⟩)]

lemma london_ground_linear_zero (g:LondonAtomicH1Graph μ){L:ℝ}(hL:0≤L)(hg:g∈londonAtomicDirichlet μ L)
    (hEven:londonAtomicReflection μ g=g)(v:E):
    Integrable (fun x:E=>(g.1 x)^2*⟪v,x⟫_ℝ) μ ∧ (∫x:E,(g.1 x)^2*⟪v,x⟫_ℝ ∂μ)=0:=by
  let ρ:=fun x:E=>(g.1 x)^2
  have hρ:Integrable ρ μ:=(Lp.memLp g.1).integrable_sq
  have hS:=actual_london_dirichlet_zero_exterior μ L g hg
  have hI:Integrable (fun x:E=>ρ x*⟪v,x⟫_ℝ) μ:=by
    apply (hρ.norm.mul_const (‖v‖*L)).mono' (hρ.1.mul (continuous_const.inner continuous_id).aestronglyMeasurable)
    filter_upwards [hS] with x hx
    change ‖ρ x*⟪v,x⟫_ℝ‖≤‖ρ x‖*(‖v‖*L)
    by_cases h:L≤‖x‖
    · simp [ρ,hx h]
    · rw [norm_mul,Real.norm_eq_abs ⟪v,x⟫_ℝ]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (le_of_not_ge h) (norm_nonneg v))) (norm_nonneg _)
  refine ⟨hI,?_⟩
  let F:=fun x:E=>ρ x*⟪v,x⟫_ℝ
  let N:E≃ₗᵢ[ℝ] E:=LinearIsometryEquiv.neg ℝ
  have hN:=london_orthogonal_haar_preserves μ N
  have hM:=hN.integral_comp N.toHomeomorph.measurableEmbedding F
  change (∫x:E,F (-x) ∂μ)=∫x:E,F x ∂μ at hM
  have hAE:=(london_atomic_reflect_ae μ g).1
  rw [hEven] at hAE
  have H:(fun x:E=>F (-x))=ᶠ[ae μ] fun x=> -F x:=by
    filter_upwards [hAE] with x hx
    unfold F ρ
    rw [←hx,inner_neg_right]
    ring
  rw [integral_congr_ae H,integral_neg] at hM
  linarith only [hM]

/-- Every one-site vacuum block of the true Taylor residual vanishes.
This holds for each fixed other coordinate, not just for the
vacuum-vacuum pair, and is crucial for a uniform lower bound. -/
theorem actual_london_neutral_taylor_single_vacuum_zero (hDim:Module.finrank ℝ E=3)
    (g:LondonAtomicH1Graph μ){L R:ℝ}(hL:0≤L)(hR:0≤R)(hg:g∈londonAtomicDirichlet μ L)(hMg:‖g.1‖=1)
    (hRot:∀A:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ A g=g)(a:E)(ha:0<‖a‖)(hLs:L≤‖a‖/10)(hRs:R≤‖a‖/10)(z:E):
    (∫x:E,(g.1 x)^2*londonNeutralTaylorResidual a L R (x,z) ∂μ)=0:=by
  by_cases hz:‖z‖≤R
  · have hSep:L+‖z‖<‖a‖:=by linarith only [ha,hLs,hRs,hz]
    have H:=actual_london_local_ground_neutral_zero μ hDim g hL hg hMg hRot a z hSep
    let e:=‖a‖⁻¹•a
    let D:=fun x:E=>(g.1 x)^2*londonDipoleAngular e x z
    have hEven:londonAtomicReflection μ g=g:=hRot (LinearIsometryEquiv.neg ℝ)
    have hDz:=london_ground_linear_zero μ g hL hg hEven z
    have hDe:=london_ground_linear_zero μ g hL hg hEven e
    have he:D=(fun x:E=>(g.1 x)^2*⟪z,x⟫_ℝ)-fun x:E=>(3*⟪e,z⟫_ℝ)*((g.1 x)^2*⟪e,x⟫_ℝ):=by
      funext x;unfold D londonDipoleAngular;simp only [Pi.sub_apply];rw [real_inner_comm z x];ring
    have hDI:Integrable D μ:=he.symm ▸ hDz.1.sub (hDe.1.const_mul _)
    have hD0:(∫x:E,D x ∂μ)=0:=by
      rw [he]
      have H:=integral_sub hDz.1 (hDe.1.const_mul (3*⟪e,z⟫_ℝ))
      simp only [Pi.sub_apply] at H ⊢
      rw [H,integral_const_mul,hDz.2,hDe.2,mul_zero,sub_zero]
    have hEq:(fun x:E=>(g.1 x)^2*londonNeutralTaylorResidual a L R (x,z))=ᶠ[ae μ]
      fun x:E=>(g.1 x)^2*londonNeutralPairPotential a x z-(‖a‖^3)⁻¹*D x:=by
      filter_upwards [actual_london_dirichlet_zero_exterior μ L g hg] with x hx
      by_cases hs:L≤‖x‖
      · simp [hx hs,D]
      · have hX:‖x‖≤L:=le_of_not_ge hs
        unfold londonNeutralTaylorResidual D
        rw [if_pos ⟨hX,hz⟩]
        ring
    rw [integral_congr_ae hEq]
    have hSub:=integral_sub H.1 (hDI.const_mul ((‖a‖^3)⁻¹))
    simp only [Pi.sub_apply] at hSub
    rw [hSub,integral_const_mul,H.2,hD0,mul_zero,sub_zero]
  · have H:(fun x:E=>(g.1 x)^2*londonNeutralTaylorResidual a L R (x,z))=0:=by
      funext x
      simp [londonNeutralTaylorResidual,hz]
    rw [H];exact integral_zero _ _

#print axioms actual_london_neutral_taylor_bound
#print axioms actual_london_neutral_taylor_single_vacuum_zero
end
end LondonLower
