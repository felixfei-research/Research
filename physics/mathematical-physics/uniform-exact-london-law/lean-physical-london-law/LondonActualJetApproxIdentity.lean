import LondonActualCompactJetConvolution
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace Convolution
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 20000
set_option linter.unusedSectionVars false
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X][FiniteDimensional ℝ X]
variable (ν:Measure X)[IsAddHaarMeasure ν]

def londonC1Jet (f:X→ℝ)(x:X):LondonC1JetValue X:=(f x,fderiv ℝ f x)
lemma london_c1_jet_continuous (f:X→ℝ)(hf:ContDiff ℝ 1 f):Continuous (londonC1Jet f):=
  hf.continuous.prodMk (hf.continuous_fderiv le_rfl)

lemma london_c1_jet_compact (f:X→ℝ)(hF:HasCompactSupport f):HasCompactSupport (londonC1Jet f):=by
  apply HasCompactSupport.of_support_subset_isCompact (hF.union (hF.fderiv ℝ))
  intro x hx
  by_contra H
  have h0:f x=0:=by by_contra h;exact H (Or.inl (subset_tsupport f h))
  have h1:fderiv ℝ f x=0:=by by_contra h;exact H (Or.inr (subset_tsupport (fderiv ℝ f) h))
  exact hx (Prod.ext h0 h1)

lemma london_jet_conv_integrand_integrable (f φ:X→ℝ)(hf:ContDiff ℝ 1 f)(hφ:Continuous φ)(hΦ:HasCompactSupport φ)(x:X):
    Integrable (fun y:X=>φ y•londonC1Jet f (x-y)) ν:=by
  have hC:Continuous (fun y:X=>φ y•londonC1Jet f (x-y)):=
    hφ.smul ((london_c1_jet_continuous f hf).comp (continuous_const.sub continuous_id))
  have hS:HasCompactSupport (fun y:X=>φ y•londonC1Jet f (x-y)):=by
    apply HasCompactSupport.of_support_subset_isCompact hΦ
    intro y hy
    apply subset_tsupport
    intro h
    exact hy (by change φ y•londonC1Jet f (x-y)=0;rw [h,zero_smul])
  exact hC.integrable_of_hasCompactSupport hS

/-- Both value and total derivative of a convolution are obtained by
averaging the actual C¹ jet.  The proof differentiates the genuine
compact-support convolution, not a formal differentiation rule. -/
theorem actual_london_jet_convolution_average (f φ:X→ℝ)(hf:ContDiff ℝ 1 f)(hφ:Continuous φ)(hF:HasCompactSupport f)(hΦ:HasCompactSupport φ)(x:X):
    londonC1Jet (φ ⋆[ContinuousLinearMap.mul ℝ ℝ,ν] f) x=
      ∫y:X,φ y•londonC1Jet f (x-y) ∂ν:=by
  have hI:=london_jet_conv_integrand_integrable ν f φ hf hφ hΦ x
  have hΦI:LocallyIntegrable φ ν:=(hφ.integrable_of_hasCompactSupport hΦ : Integrable φ ν).locallyIntegrable
  have hD: fderiv ℝ (φ ⋆[ContinuousLinearMap.mul ℝ ℝ,ν] f) x=
    (φ ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR X,ν] fderiv ℝ f) x:=
    (hF.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hΦI hf x).fderiv
  apply Prod.ext
  · change (φ ⋆[ContinuousLinearMap.mul ℝ ℝ,ν] f) x=_
    change (φ ⋆[ContinuousLinearMap.mul ℝ ℝ,ν] f) x=(ContinuousLinearMap.fst ℝ ℝ (X→L[ℝ]ℝ)) (∫y:X,φ y•londonC1Jet f (x-y) ∂ν)
    rw [←(ContinuousLinearMap.fst ℝ ℝ (X→L[ℝ]ℝ)).integral_comp_comm hI]
    rfl
  · change fderiv ℝ (φ ⋆[ContinuousLinearMap.mul ℝ ℝ,ν] f) x=_
    change fderiv ℝ (φ ⋆[ContinuousLinearMap.mul ℝ ℝ,ν] f) x=(ContinuousLinearMap.snd ℝ ℝ (X→L[ℝ]ℝ)) (∫y:X,φ y•londonC1Jet f (x-y) ∂ν)
    rw [hD,←(ContinuousLinearMap.snd ℝ ℝ (X→L[ℝ]ℝ)).integral_comp_comm hI]
    rfl

/-- A compact C¹ function and its entire Fréchet derivative are uniformly
approximated by any normalized nonnegative approximate identity with a
sufficiently small support radius. The bound is uniform on the whole
physical configuration space. -/
theorem actual_london_uniform_jet_approx_identity (f:X→ℝ)(hf:ContDiff ℝ 1 f)(hF:HasCompactSupport f){ε:ℝ}(hε:0<ε):
    ∃δ:ℝ,0<δ ∧ ∀φ:X→ℝ,ContDiff ℝ 1 φ→HasCompactSupport φ→
      (∀y,0≤φ y)→(∫y,φ y ∂ν)=1→(∀y,δ≤‖y‖→φ y=0)→
      ∀x:X,‖londonC1Jet (φ ⋆[ContinuousLinearMap.mul ℝ ℝ,ν] f) x-londonC1Jet f x‖≤ε:=by
  have hUC:UniformContinuous (londonC1Jet f):=(london_c1_jet_compact f hF).uniformContinuous_of_continuous (london_c1_jet_continuous f hf)
  obtain ⟨δ,hδ,hNear⟩:=Metric.uniformContinuous_iff.mp hUC ε hε
  refine ⟨δ,hδ,?_⟩
  intro φ hφ hΦ hPos hMass hSupp x
  let A:=fun y:X=>φ y•londonC1Jet f (x-y)
  let B:=fun y:X=>φ y•londonC1Jet f x
  have hA:Integrable A ν:=london_jet_conv_integrand_integrable ν f φ hf hφ.continuous hΦ x
  have hφI:Integrable φ ν:=hφ.continuous.integrable_of_hasCompactSupport hΦ
  have hB:Integrable B ν:=hφI.smul_const _
  have hBint:(∫y:X,B y ∂ν)=londonC1Jet f x:=by
    unfold B
    rw [integral_smul_const,hMass,one_smul]
  have hSub:(∫y:X,A y ∂ν)-londonC1Jet f x=∫y:X,A y-B y ∂ν:=by
    rw [integral_sub hA hB,hBint]
  rw [actual_london_jet_convolution_average ν f φ hf hφ.continuous hF hΦ x]
  change ‖(∫y:X,A y ∂ν)-londonC1Jet f x‖≤ε
  rw [hSub]
  calc
    _≤∫y:X,ε*φ y ∂ν:=by
      apply norm_integral_le_of_norm_le (hφI.const_mul ε)
      filter_upwards [] with y
      by_cases h:‖y‖<δ
      · unfold A B
        rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hPos y),mul_comm ε]
        apply mul_le_mul_of_nonneg_left _ (hPos y)
        have hdist:dist (x-y) x<δ:=by simpa [dist_eq_norm] using h
        simpa only [dist_eq_norm] using (hNear hdist).le
      · simp [A,B,hSupp y (le_of_not_gt h)]
    _=ε:=by rw [integral_const_mul,hMass,mul_one]

#print axioms actual_london_jet_convolution_average
#print axioms actual_london_uniform_jet_approx_identity
end
end LondonLower
