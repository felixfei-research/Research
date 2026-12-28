import RubinsteinDukeGaussianGridApproximation
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

/-- Finite-dimensional comparator identification. The comparator requires
an explicit polynomial moment identity and a compact-domain approximation
bound, with a finite fourth-moment tail constant. These hypotheses express
the external Gaussian integration facts; they are independent of convergence
of the actual native chain. -/
theorem rd_actual_grid_limit_identified_by_comparator (d T:ℝ)(hd:0≤d)(hT:0≤T)(r:ℕ)(hr:0<r)
    (f:List ℝ→ℝ)(M:ℝ)(hM:0≤M)(hf:∀ xs,xs.length=r→0≤f xs ∧ f xs≤1)
    (hLip:∀ xs ys:List ℝ,xs.length=r→ys.length=r→|f xs-f ys|≤M*rdListDistance xs ys)
    (z:ℂ)(hz:Tendsto (fun n=>rdComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))) atTop (𝓝 z))
    (g:ℂ)(D:ℝ)(hD:0≤D)
    (hG:∀ (K R δ:ℝ)(N:ℕ)(P:List RDFourierTerm),0<K→0<R→R≤K→0<δ→0<N→
       (∀ t∈P,t.2.length=r)→
       (∀ xs:List ℝ,xs.length=r→(rdSineBernsteinApprox r N K f xs:ℂ)=rdFourierSum P xs)→
       ‖rdGaussianFourierPolynomialValue d T r P-g‖≤
          (r:ℝ)*(2*K*M)*(δ+1/(4*δ*(N:ℝ)))+(r:ℝ)*M*(R^3/K^2)+D/R^4):
    z=g:=by
  let C:=(r:ℝ)*(64*(1+2*(2*d+1))^2*(T/(r:ℝ))^2)
  have hC:0≤C:=by dsimp [C];positivity
  by_contra h
  let ε:=‖z-g‖/4
  have hε:0<ε:=by unfold ε;exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) (by norm_num)
  obtain ⟨K,R,δ,N,hK,hR,hRK,hδ,hN,hE⟩:=rd_compact_fourier_error_parameters r M (C+D) ε hM (add_nonneg hC hD) hε
  obtain ⟨P,hP,hEq⟩:=rd_sine_bernstein_fourier r N K f
  have HA:=rd_actual_grid_limit_fourier_approximation d T hd hT r N hr hN K R M δ hK hR hRK hM hδ f hf hLip z hz P hP hEq
  have HG:=hG K R δ N P hK hR hRK hδ hN hP hEq
  have he1:‖rdGaussianFourierPolynomialValue d T r P-z‖<ε:=by
    refine HA.trans_lt ?_
    rw [show (r:ℝ)*(64*(1+2*(2*d+1))^2*(T/(r:ℝ))^2/R^4)=C/R^4 by dsimp [C];ring]
    rw [add_div] at hE
    linarith [div_nonneg hD (pow_nonneg hR.le 4)]
  have he2:‖rdGaussianFourierPolynomialValue d T r P-g‖<ε:=by
    refine HG.trans_lt ?_
    rw [add_div] at hE
    linarith [div_nonneg hC (pow_nonneg hR.le 4)]
  have H:=norm_add_le (z-rdGaussianFourierPolynomialValue d T r P) (rdGaussianFourierPolynomialValue d T r P-g)
  rw [show z-rdGaussianFourierPolynomialValue d T r P+(rdGaussianFourierPolynomialValue d T r P-g)=z-g by ring] at H
  rw [norm_sub_rev z (rdGaussianFourierPolynomialValue d T r P)] at H
  dsimp [ε] at he1 he2
  have hpos:0<‖z-g‖:=norm_pos_iff.mpr (sub_ne_zero.mpr h)
  linarith

/-- If externally evaluated Gaussian grid span tests converge to a given
continuum range fraction, native grid refinement transfers that value to
the actual stationary deterministic clock. The hypothesis is on numerical
Gaussian comparison values, not on the actual chain. -/
theorem rd_actual_deterministic_range_identified_by_grid (d T:ℝ)(hd:0<d)(hT:0≤T)
    (g:ℕ→ℝ)(z:ℝ)(hg:Tendsto g atTop (𝓝 z))
    (hgrid:∀ r:ℕ,0<r→Tendsto (fun n:ℕ=>rdExpectation (occDensity d) (rdDeterministicGridRangeSurvival n d T r))
      atTop (𝓝 (g r))):
    Tendsto (fun n:ℕ=>rdExpectation (occDensity d) (rdDeterministicWeightedRangeSurvival n d T))
      atTop (𝓝 z):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r₀,hr₀,hA⟩:=rd_stationary_grid_fraction_refinement d T (ε/4) hd hT (by positivity)
  have H:=Metric.tendsto_nhds.mp hg (ε/4) (by positivity)
  obtain ⟨r₁,hr₁⟩:=eventually_atTop.mp H
  let r:=max r₀ r₁
  have hr:0<r:=hr₀.trans_le (le_max_left ..)
  have H1:=hA r (le_max_left ..)
  have H2:=Metric.tendsto_nhds.mp (hgrid r hr) (ε/4) (by positivity)
  filter_upwards [H1,H2] with n H1 H2
  let u:=rdExpectation (occDensity d) (rdDeterministicWeightedRangeSurvival n d T)
  let v:=rdExpectation (occDensity d) (rdDeterministicGridRangeSurvival n d T r)
  have H3:=hr₁ r (le_max_right ..)
  have H4:=dist_triangle u v z
  have H5:=dist_triangle v (g r) z
  change |u-v|<ε/4 at H1
  rw [←Real.dist_eq] at H1
  change dist v (g r)<ε/4 at H2
  change dist u z<ε
  linarith

/-- Actual deterministic and Poisson-clock span means identified by Gaussian
Fourier grid values and their continuum-grid limit. The only comparator
inputs are the Gaussian integration error bound and convergence of its
grid range test; no convergence of an actual chain is assumed. -/
theorem rd_actual_survival_mean_gaussian_comparator (d T:ℝ)(hd:0<d)(hT:0≤T)
    (g:ℕ→ℝ)(z:ℝ)(hg:Tendsto g atTop (𝓝 z))
    (D:ℕ→ℝ)(hD:∀ r,0≤D r)
    (hGaussian:∀ (r N:ℕ)(K R δ:ℝ)(P:List RDFourierTerm),0<r→0<K→0<R→R≤K→0<δ→0<N→
       (∀ t∈P,t.2.length=r)→
       (∀ xs:List ℝ,xs.length=r→
          (rdSineBernsteinApprox r N K (rdGridPositivePartTest (occDensity d)) xs:ℂ)=rdFourierSum P xs)→
       ‖rdGaussianFourierPolynomialValue d T r P-(g r:ℂ)‖≤
          (r:ℝ)*(2*K*(2/occDensity d))*(δ+1/(4*δ*(N:ℝ)))+
          (r:ℝ)*(2/occDensity d)*(R^3/K^2)+D r/R^4):
    Tendsto (fun n:ℕ=>rdExpectation (occDensity d) (rdDeterministicWeightedRangeSurvival n d T)) atTop (𝓝 z) ∧
    Tendsto (fun n:ℕ=>rdExpectation (occDensity d) (rdPoissonWeightedRangeSurvival n d ((rdLength n)^3*T))) atTop (𝓝 z):=by
  have hρ:0<occDensity d:=by unfold occDensity;positivity
  let f:=rdGridPositivePartTest (occDensity d)
  have hgrid (r:ℕ)(hr:0<r):
      Tendsto (fun n:ℕ=>rdExpectation (occDensity d) (rdDeterministicGridRangeSurvival n d T r)) atTop (𝓝 (g r)):=by
    obtain ⟨w,hw⟩:=rd_actual_grid_bounded_lipschitz_limit d T hd.le hT r hr f (2/occDensity d)
      (by positivity) (fun xs _=>rd_grid_positive_part_range _ hρ xs)
      (fun xs ys hx hy=>rd_grid_positive_part_lipschitz _ hρ xs ys (hx.trans hy.symm))
    have He:=rd_actual_grid_limit_identified_by_comparator d T hd.le hT r hr f (2/occDensity d)
      (by positivity) (fun xs _=>rd_grid_positive_part_range _ hρ xs)
      (fun xs ys hx hy=>rd_grid_positive_part_lipschitz _ hρ xs ys (hx.trans hy.symm))
      w hw (g r:ℂ) (D r) (hD r) (fun K R δ N P hK hR hRK hδ hN hP hEq=>
        hGaussian r N K R δ P hr hK hR hRK hδ hN hP hEq)
    rw [He] at hw
    have H:=Complex.continuous_re.continuousAt.tendsto.comp hw
    rw [Complex.ofReal_re] at H
    apply H.congr
    intro n
    change (rdComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))).re=_
    unfold rdComplexGridExpectation
    rw [rd_complex_stationary_word_ofReal,Complex.ofReal_re]
    unfold rdDeterministicGridRangeSurvival
    congr 1
    funext S
    congr 1
    funext as
    exact (rd_native_grid_range_test_exact d hd _ r S as).symm
  have H:=rd_actual_deterministic_range_identified_by_grid d T hd hT g z hg hgrid
  have H2:=(rd_stationary_poisson_deterministic_range_limit d T hd hT).add H
  simp only [sub_add_cancel,zero_add] at H2
  exact ⟨H,H2⟩

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_actual_grid_limit_identified_by_comparator
#print axioms RubinsteinDuke.rd_actual_deterministic_range_identified_by_grid

#print axioms RubinsteinDuke.rd_actual_survival_mean_gaussian_comparator
