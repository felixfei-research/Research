import RubinsteinDukeGaussianGridComparator
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

noncomputable def rdStationaryGridTestExpectation (n:ℕ)(d T:ℝ)(r:ℕ)(f:List ℝ→ℝ):ℝ:=
  rdExpectation (occDensity d) (fun S=>rdAttemptWordExpectation n d
    (r*rdCubicClockAttemptCount n d (T/(r:ℝ)))
    (fun as=>f (rdNativeGridIncrementList d (rdCubicClockAttemptCount n d (T/(r:ℝ))) S as r)))

def RDGaussianGridTestComparator (d T:ℝ)(r:ℕ)(f:List ℝ→ℝ)(M g:ℝ):Prop:=
  ∃ D:ℝ,0≤D ∧ ∀ (K R δ:ℝ)(N:ℕ)(P:List RDFourierTerm),0<K→0<R→R≤K→0<δ→0<N→
       (∀ t∈P,t.2.length=r)→
       (∀ xs:List ℝ,xs.length=r→(rdSineBernsteinApprox r N K f xs:ℂ)=rdFourierSum P xs)→
       ‖rdGaussianFourierPolynomialValue d T r P-(g:ℂ)‖≤
          (r:ℝ)*(2*K*M)*(δ+1/(4*δ*(N:ℝ)))+(r:ℝ)*M*(R^3/K^2)+D/R^4

theorem rd_stationary_grid_test_comparator_limit (d T:ℝ)(hd:0≤d)(hT:0≤T)(r:ℕ)(hr:0<r)
    (f:List ℝ→ℝ)(M g:ℝ)(hM:0≤M)(hf:∀ xs,xs.length=r→0≤f xs ∧ f xs≤1)
    (hLip:∀ xs ys:List ℝ,xs.length=r→ys.length=r→|f xs-f ys|≤M*rdListDistance xs ys)
    (hG:RDGaussianGridTestComparator d T r f M g):
    Tendsto (fun n=>rdStationaryGridTestExpectation n d T r f) atTop (𝓝 g):=by
  obtain ⟨D,hD,hGaussian⟩:=hG
  obtain ⟨z,hz⟩:=rd_actual_grid_bounded_lipschitz_limit d T hd hT r hr f M hM hf hLip
  have He:=rd_actual_grid_limit_identified_by_comparator d T hd hT r hr f M hM hf hLip
    z hz (g:ℂ) D hD hGaussian
  rw [He] at hz
  have H:=Complex.continuous_re.continuousAt.tendsto.comp hz
  rw [Complex.ofReal_re] at H
  apply H.congr
  intro n
  change (rdComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))).re=_
  unfold rdComplexGridExpectation rdStationaryGridTestExpectation
  rw [rd_complex_stationary_word_ofReal,Complex.ofReal_re]

theorem rd_grid_span_threshold_dominated (κ b:ℝ)(hb:0<b)(hκ:κ<b)(xs:List ℝ):
    (if rdRealIncrementSpan xs≤κ then (1:ℝ) else 0)≤
      (b/(b-κ))*rdGridPositivePartTest b xs:=by
  have hdiff:0<b-κ:=sub_pos.mpr hκ
  unfold rdGridPositivePartTest
  rw [show b/(b-κ)*(max 0 (b-rdRealIncrementSpan xs)/b)=max 0 (b-rdRealIncrementSpan xs)/(b-κ) by field_simp]
  classical
  by_cases h:rdRealIncrementSpan xs≤κ
  · rw [if_pos h,le_div_iff₀ hdiff,one_mul]
    linarith [le_max_right (0:ℝ) (b-rdRealIncrementSpan xs)]
  · rw [if_neg h]
    positivity

theorem rd_stationary_grid_threshold_dominated (n:ℕ)(d T κ b:ℝ)(hd:0≤d)(hb:0<b)(hκ:κ<b)(r:ℕ):
    rdExpectation (occDensity d) (rdDeterministicGridSpanThreshold n d T (κ*rdLength n) r)≤
      (b/(b-κ))*rdStationaryGridTestExpectation n d T r (rdGridPositivePartTest b):=by
  let m:=rdCubicClockAttemptCount n d (T/(r:ℝ))
  let f:=rdGridPositivePartTest b
  let c:=b/(b-κ)
  have hc:0≤c:=div_nonneg hb.le (sub_nonneg.mpr hκ.le)
  have H (S:Finset (Fin (n+1))):rdDeterministicGridSpanThreshold n d T (κ*rdLength n) r S≤
      c*rdAttemptWordExpectation n d (r*m) (fun as=>f (rdNativeGridIncrementList d m S as r)):=by
    unfold rdDeterministicGridSpanThreshold
    have HH:=rd_attempt_word_expectation_mono n d hd (r*m)
      (rdNativeGridThreshold d m r S (κ*rdLength n))
      (fun as=>c*f (rdNativeGridIncrementList d m S as r)) (fun as=>by
        rw [rd_native_grid_threshold_test_exact d κ m r S as]
        exact rd_grid_span_threshold_dominated κ b hb hκ _)
    rw [rd_attempt_word_expectation_smul] at HH
    exact HH
  have hρ:=rdOccDensity_interval d hd
  have HE:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 _ _ H
  change _≤rdExpectation (occDensity d) (c • (fun S=>rdAttemptWordExpectation n d (r*m)
    (fun as=>f (rdNativeGridIncrementList d m S as r)))) at HE
  rw [map_smul,smul_eq_mul] at HE
  exact HE

/-- Actual deterministic span event bound from an enlarged-grid positive-part
Gaussian comparator. No indicator distribution convergence or Brownian
range atomlessness is required. -/
theorem rd_actual_deterministic_threshold_upper_from_grid_mean (d T κ b η:ℝ)
    (hd:0≤d)(hT:0≤T)(hb:0<b)(hη:0<η)(hbκ:κ+4*η<b)
    (g:ℕ→ℝ)(G:ℝ)(hG:∀ᶠ r:ℕ in atTop,g r≤G)
    (hGaussian:∀ r:ℕ,0<r→RDGaussianGridTestComparator d T r (rdGridPositivePartTest b) (2/b) (g r))
    (ζ:ℝ)(hζ:0<ζ):
    ∀ᶠ n:ℕ in atTop,
    rdExpectation (occDensity d) (rdDeterministicWeightedSpanThreshold n d T (κ*rdLength n))≤
      (b/(b-(κ+4*η)))*G+ζ:=by
  let κ':=κ+4*η
  let c:=b/(b-κ')
  have hc:0<c:=div_pos hb (sub_pos.mpr hbκ)
  obtain ⟨r₀,hr₀,hR⟩:=rd_stationary_grid_threshold_refinement d T η (ζ/3) hd hT hη (by positivity)
    (fun n=>κ*rdLength n)
  obtain ⟨r₁,hr₁⟩:=eventually_atTop.mp hG
  let r:=max r₀ r₁
  have hr:0<r:=hr₀.trans_le (le_max_left ..)
  have HG:=hr₁ r (le_max_right ..)
  have H1:=hR r (le_max_left ..)
  have HL:=rd_stationary_grid_test_comparator_limit d T hd hT r hr (rdGridPositivePartTest b) (2/b) (g r)
    (by positivity) (fun xs _=>rd_grid_positive_part_range b hb xs)
    (fun xs ys hx hy=>rd_grid_positive_part_lipschitz b hb xs ys (hx.trans hy.symm)) (hGaussian r hr)
  have H2:=Metric.tendsto_nhds.mp HL (ζ/(3*c)) (by positivity)
  filter_upwards [H1,H2] with n H1 H2
  have H3:=H1.1
  rw [show κ*rdLength n+4*η*rdLength n=κ'*rdLength n by dsimp [κ'];ring] at H3
  have H4:=rd_stationary_grid_threshold_dominated n d T κ' b hd hb hbκ r
  rw [Real.dist_eq] at H2
  have H5:rdStationaryGridTestExpectation n d T r (rdGridPositivePartTest b)≤g r+ζ/(3*c):=by
    linarith [(le_abs_self _).trans_lt H2]
  have H6:=mul_le_mul_of_nonneg_left H5 hc.le
  have H7:=mul_le_mul_of_nonneg_left HG hc.le
  change _≤c*_ at H4
  change _≤c*G+ζ
  have H8:c*(g r+ζ/(3*c))=c*g r+ζ/3:=by field_simp
  rw [H8] at H6
  linarith

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_stationary_grid_test_comparator_limit
#print axioms RubinsteinDuke.rd_stationary_grid_threshold_dominated
#print axioms RubinsteinDuke.rd_actual_deterministic_threshold_upper_from_grid_mean
