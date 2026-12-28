import RubinsteinDukeSimpleWalkGridTests
open Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_walk_grid_compact_approximation_error (n:ℕ)(d T:ℝ)(hd:0≤d)(hT:0≤T)
    (r N:ℕ)(hN:0<N)(K R M δ:ℝ)(hK:0<K)(hR:0<R)(hRK:R≤K)(hM:0≤M)(hδ:0<δ)
    (f:List ℝ→ℝ)(hf:∀ xs,xs.length=r→0≤f xs ∧ f xs≤1)
    (hLip:∀ xs ys:List ℝ,xs.length=r→ys.length=r→|f xs-f ys|≤M*rdListDistance xs ys):
    ‖rdWalkComplexGridExpectation n d T r (fun xs=>(rdSineBernsteinApprox r N K f xs:ℂ))-
      rdWalkComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))‖≤
      (r:ℝ)*(2*K*M)*(δ+1/(4*δ*(N:ℝ)))+(r:ℝ)*M*(R^3/K^2)+
      (3*(r:ℝ)*(rdWalkVariance d*(T/(r:ℝ)))^2)/R^4:=by
  let m:=rdWalkCount (rdWalkVariance d) (T/(r:ℝ)) n
  let e:=(r:ℝ)*(2*K*M)*(δ+1/(4*δ*(N:ℝ)))+(r:ℝ)*M*(R^3/K^2)
  have he:0≤e:=by dsimp [e];positivity
  let X:=fun as=>rdWalkGridIncrementList m (rdWalkDen n) as r
  have H:=rd_sign_word_norm_diff (r*m) (fun as=>(rdSineBernsteinApprox r N K f (X as):ℂ))
    (fun as=>(f (X as):ℂ))
  have HH:=rd_sign_word_mono (r*m) (fun as=>‖(rdSineBernsteinApprox r N K f (X as):ℂ)-(f (X as):ℂ)‖)
    (fun as=>e+rdGridFourthSum (X as)/R^4) (fun as _=>by
      have hlen:(X as).length=r:=rd_walk_grid_increment_length _ _ _ _
      change ‖(rdSineBernsteinApprox r N K f (X as):ℂ)-(f (X as):ℂ)‖≤_
      rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      by_cases h:∀ x∈X as,|x|≤R
      · have H1:=rd_sine_bernstein_compact_error r N hN K R M δ hK hR.le hRK hM hδ f hLip _ hlen h
        exact H1.trans (le_add_of_nonneg_right (div_nonneg (rd_grid_fourth_sum_nonnegative _) (pow_nonneg hR.le _)))
      · push_neg at h
        obtain ⟨x,hx,hxR⟩:=h
        have H4:=rd_grid_member_fourth_le_sum (X as) x hx
        have H5:R^4≤x^4:=by
          rw [←show |x|^4=x^4 by nlinarith only [congrArg (fun y:ℝ=>y^2) (sq_abs x)]]
          exact pow_le_pow_left₀ hR.le hxR.le 4
        have H6:1≤rdGridFourthSum (X as)/R^4:=(le_div_iff₀ (pow_pos hR _)).mpr (by simpa using H5.trans H4)
        have HA:=rd_sine_bernstein_range r N hN K f hf (X as)
        have HF:=hf (X as) hlen
        rw [abs_le]
        constructor <;> linarith [HA.1,HA.2,HF.1,HF.2])
  rw [rd_sign_word_add,rd_sign_word_constant,
    show (fun as:List Bool=>rdGridFourthSum (X as)/R^4)=(fun as=>(R^4)⁻¹*rdGridFourthSum (X as)) by funext as;ring,
    rd_sign_word_smul] at HH
  have HB:=mul_le_mul_of_nonneg_left (rd_walk_grid_fourth_sum_bound n d T hd hT r)
    (inv_nonneg.mpr (pow_nonneg hR.le 4))
  exact H.trans (HH.trans (by dsimp [X,m] at *;exact add_le_add_left (by simpa [div_eq_mul_inv,mul_comm] using HB) _))

/-- Actual finite-dimensional test limit equals the explicit symmetric
walk grid test limit. The proof uses only their matched Fourier limits
and finite native/comparator moment-tail bounds. -/
theorem rd_walk_grid_bounded_test_matches_actual (d T:ℝ)(hd:0≤d)(hT:0≤T)(r:ℕ)(hr:0<r)
    (f:List ℝ→ℝ)(M:ℝ)(hM:0≤M)(hf:∀ xs,xs.length=r→0≤f xs ∧ f xs≤1)
    (hLip:∀ xs ys:List ℝ,xs.length=r→ys.length=r→|f xs-f ys|≤M*rdListDistance xs ys)
    (z:ℂ)(hz:Tendsto (fun n=>rdComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))) atTop (𝓝 z)):
    Tendsto (fun n=>rdWalkComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))) atTop (𝓝 z):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C:=(r:ℝ)*(64*(1+2*(2*d+1))^2*(T/(r:ℝ))^2)
  let D:=3*(r:ℝ)*(rdWalkVariance d*(T/(r:ℝ)))^2
  have hC:0≤C:=by dsimp [C];positivity
  have hD:0≤D:=by dsimp [D];positivity
  obtain ⟨K,R,δ,N,hK,hR,hRK,hδ,hN,hE⟩:=rd_compact_fourier_error_parameters r M (C+D) (ε/4) hM
    (add_nonneg hC hD) (by positivity)
  obtain ⟨P,hP,hEq⟩:=rd_sine_bernstein_fourier r N K f
  let zP:=rdGaussianFourierPolynomialValue d T r P
  have HV:Tendsto (fun n=>rdWalkComplexGridExpectation n d T r (fun xs=>(rdSineBernsteinApprox r N K f xs:ℂ))) atTop (𝓝 zP):=by
    apply (rd_walk_grid_fourier_sum_limit d T hd hT r hr P hP).congr
    intro n
    unfold rdWalkComplexGridExpectation
    apply rd_sign_word_congr_support
    intro as _
    exact (hEq _ (rd_walk_grid_increment_length _ _ _ _)).symm
  have H1:=Metric.tendsto_nhds.mp HV (ε/4) (by positivity)
  have H2:=rd_actual_grid_limit_fourier_approximation d T hd hT r N hr hN K R M δ hK hR hRK hM hδ f hf hLip z hz P hP hEq
  rw [add_div] at hE
  have H3:‖zP-z‖<ε/4:=by
    refine H2.trans_lt ?_
    rw [show (r:ℝ)*(64*(1+2*(2*d+1))^2*(T/(r:ℝ))^2/R^4)=C/R^4 by dsimp [C];ring]
    linarith [div_nonneg hD (pow_nonneg hR.le 4)]
  filter_upwards [H1] with n H1
  let u:=rdWalkComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))
  let v:=rdWalkComplexGridExpectation n d T r (fun xs=>(rdSineBernsteinApprox r N K f xs:ℂ))
  have H4:‖v-u‖<ε/4:=by
    refine (rd_walk_grid_compact_approximation_error n d T hd hT r N hN K R M δ hK hR hRK hM hδ f hf hLip).trans_lt ?_
    change _+D/R^4<ε/4
    linarith [div_nonneg hC (pow_nonneg hR.le 4)]
  change dist u z<ε
  have H5:=dist_triangle u v z
  have H6:=dist_triangle v zP z
  change dist v zP<ε/4 at H1
  -- use the metric form for each individual term
  have H7:dist u v<ε/4:=by rw [dist_eq_norm,norm_sub_rev];exact H4
  have H8:dist zP z<ε/4:=by rw [dist_eq_norm];exact H3
  have H9:=dist_triangle u v z
  have H10:=dist_triangle v zP z
  linarith

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_walk_grid_compact_approximation_error
#print axioms RubinsteinDuke.rd_walk_grid_bounded_test_matches_actual
