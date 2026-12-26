import LondonActualGlobalWeakConvolution
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace Convolution
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X][FiniteDimensional ℝ X]
variable (ν:Measure X)[IsAddHaarMeasure ν]

lemma london_bounded_mul_L2 (g f:X→ℝ)(hgm:Measurable g)(hg:∃C:ℝ,∀x,‖g x‖≤C)(hf:MemLp f 2 ν):
    MemLp (fun x=>g x*f x) 2 ν:=by
  obtain ⟨C,hC⟩:=hg
  refine (hf.norm.const_mul C).mono' (hgm.aestronglyMeasurable.mul hf.1) ?_
  exact Eventually.of_forall (fun x=>by rw [norm_mul];exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

lemma london_directional_fderiv_compact (χ:X→ℝ)(hχ:ContDiff ℝ 1 χ)(hχS:HasCompactSupport χ)(v:X):
    Continuous (fun x=>fderiv ℝ χ x v) ∧ HasCompactSupport (fun x=>fderiv ℝ χ x v):=by
  exact ⟨(hχ.continuous_fderiv le_rfl).clm_apply continuous_const,
    (hχS.fderiv ℝ).comp_left (g:=fun c:X→L[ℝ]ℝ=>c v) (by simp)⟩

/-- Exact weak product rule with a compactly supported C¹ multiplier.
The derivative is derived by applying the original weak identity to
the product of that multiplier and the test function. -/
theorem actual_london_weak_cutoff_product (v:X)(f D χ:X→ℝ)
    (hf:MemLp f 2 ν)(hD:MemLp D 2 ν)(hW:londonWeakDirectional ν v f D)
    (hχ:ContDiff ℝ 1 χ)(hχS:HasCompactSupport χ):
    let F:=fun x=>χ x*f x
    let G:=fun x=>χ x*D x+(fderiv ℝ χ x v)*f x
    MemLp F 2 ν ∧ MemLp G 2 ν ∧ HasCompactSupport F ∧ HasCompactSupport G ∧
      londonWeakDirectional ν v F G:=by
  intro F G
  let χD:=fun x=>fderiv ℝ χ x v
  have hCD:=london_directional_fderiv_compact χ hχ hχS v
  have hBχ:=hχS.exists_bound_of_continuous hχ.continuous
  have hBD:=hCD.2.exists_bound_of_continuous hCD.1
  have hF:MemLp F 2 ν:=london_bounded_mul_L2 ν χ f hχ.continuous.measurable hBχ hf
  have hG1:MemLp (fun x=>χ x*D x) 2 ν:=london_bounded_mul_L2 ν χ D hχ.continuous.measurable hBχ hD
  have hG2:MemLp (fun x=>χD x*f x) 2 ν:=london_bounded_mul_L2 ν χD f hCD.1.measurable hBD hf
  have hG:MemLp G 2 ν:=hG1.add hG2
  have hFs:HasCompactSupport F:=by
    apply HasCompactSupport.of_support_subset_isCompact hχS
    intro x hx
    apply subset_tsupport
    intro h
    exact hx (by change χ x*f x=0;rw [h,zero_mul])
  have hGs:HasCompactSupport G:=by
    apply HasCompactSupport.of_support_subset_isCompact (hχS.union hCD.2)
    intro x hx
    by_contra ho
    have h1:χ x=0:=by by_contra h;exact ho (Or.inl (subset_tsupport χ h))
    have h2:χD x=0:=by by_contra h;exact ho (Or.inr (subset_tsupport χD h))
    exact hx (by change χ x*D x+χD x*f x=0;rw [h1,h2,zero_mul,zero_mul,add_zero])
  refine ⟨hF,hG,hFs,hGs,?_⟩
  intro φ hφ hφS
  let φD:=fun x=>fderiv ℝ φ x v
  have hφD:=london_directional_fderiv_compact φ hφ hφS v
  have hφ2:MemLp φ 2 ν:=hφ.continuous.memLp_of_hasCompactSupport hφS
  have hφD2:MemLp φD 2 ν:=hφD.1.memLp_of_hasCompactSupport hφD.2
  have hχφ:ContDiff ℝ 1 (fun x=>χ x*φ x):=hχ.mul hφ
  have hχφS:HasCompactSupport (fun x=>χ x*φ x):=by
    apply HasCompactSupport.of_support_subset_isCompact hχS
    intro x hx;apply subset_tsupport;intro h;exact hx (by change χ x*φ x=0;rw [h,zero_mul])
  have hDer(y:X):deriv (fun t:ℝ=>(χ (y+t•v))*(φ (y+t•v))) 0=χD y*φ y+χ y*φD y:=by
    have hLine:HasDerivAt (fun t:ℝ=>y+t•v) v 0:=by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
    have h1:HasFDerivAt χ (fderiv ℝ χ y) (y+(0:ℝ)•v):=by simpa using ((hχ.differentiable le_rfl) y).hasFDerivAt
    have h2:HasFDerivAt φ (fderiv ℝ φ y) (y+(0:ℝ)•v):=by simpa using ((hφ.differentiable le_rfl) y).hasFDerivAt
    have H:=(h1.comp_hasDerivAt 0 hLine).mul (h2.comp_hasDerivAt 0 hLine)
    simpa [Function.comp_def,χD,φD] using H.deriv
  have hw:=hW (fun x=>χ x*φ x) hχφ hχφS
  simp_rw [hDer] at hw
  have hE1:Integrable (fun x=>χ x*D x*φ x) ν:=hG1.integrable_mul hφ2
  have hE2:Integrable (fun x=>χD x*f x*φ x) ν:=hG2.integrable_mul hφ2
  have hE3:Integrable (fun x=>χ x*f x*φD x) ν:=hF.integrable_mul hφD2
  have e1:(fun x=>D x*(χ x*φ x))=(fun x=>χ x*D x*φ x):=by funext x;ring
  have e2:(fun x=>f x*(χD x*φ x+χ x*φD x))=(fun x=>χD x*f x*φ x+χ x*f x*φD x):=by funext x;ring
  rw [e1,e2,integral_add hE2 hE3] at hw
  change (∫x,(χ x*D x+χD x*f x)*φ x ∂ν)=-(∫x,χ x*f x*deriv (fun t:ℝ=>φ (x+t•v)) 0 ∂ν)
  simp_rw [add_mul,london_directional_fderiv_value hφ]
  rw [integral_add hE1 hE2]
  linarith only [hw]

#print axioms actual_london_weak_cutoff_product
end
end LondonLower
