import RubinsteinDukeGridBoundedTestError
open Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_compact_fourier_error_parameters (r:ℕ)(M C ε:ℝ)(hM:0≤M)(hC:0≤C)(hε:0<ε):
    ∃ K R δ:ℝ,∃ N:ℕ,0<K ∧ 0<R ∧ R≤K ∧ 0<δ ∧ 0<N ∧
      (r:ℝ)*(2*K*M)*(δ+1/(4*δ*(N:ℝ)))+(r:ℝ)*M*(R^3/K^2)+C/R^4<ε:=by
  let R:=1+4*C/ε
  have hR:1≤R:=by dsimp [R];linarith [show 0≤4*C/ε by positivity]
  have hr:0<R:=by linarith
  have hR4:R≤R^4:=by
    calc R=R*1:=by ring
         _≤R*R^3:=mul_le_mul_of_nonneg_left (one_le_pow₀ hR) hr.le
         _=R^4:=by ring
  have HC:C/R^4<ε/4:=by
    apply (div_lt_iff₀ (pow_pos hr _)).mpr
    have H: C<ε/4*R:=by dsimp [R];field_simp; nlinarith
    exact H.trans_le (mul_le_mul_of_nonneg_left hR4 (by positivity))
  let B:=(r:ℝ)*M*R^3
  have hB:0≤B:=by dsimp [B];positivity
  let K:=1+R+4*B/ε
  have hK:1≤K:=by dsimp [K];linarith [show 0≤4*B/ε by positivity]
  have hk:0<K:=by linarith
  have hrk:R≤K:=by dsimp [K];linarith [show 0≤4*B/ε by positivity]
  have hK2:K≤K^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hK) hk.le]
  have HB:(r:ℝ)*M*(R^3/K^2)<ε/4:=by
    rw [show (r:ℝ)*M*(R^3/K^2)=B/K^2 by dsimp [B];ring]
    apply (div_lt_iff₀ (pow_pos hk _)).mpr
    have H:B<ε/4*K:=by dsimp [K];field_simp;nlinarith
    exact H.trans_le (mul_le_mul_of_nonneg_left hK2 (by positivity))
  let A:=(r:ℝ)*(2*K*M)
  have hA:0≤A:=by dsimp [A];positivity
  let δ:=ε/(4*(A+1))
  have hδ:0<δ:=by dsimp [δ];positivity
  have Hδ:A*δ<ε/4:=by
    dsimp [δ]
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0<4*(A+1))).mpr
    nlinarith
  obtain ⟨N,hN⟩:=exists_nat_gt (1+A/(δ*ε))
  have hN0:0<N:=by
    have H:1≤(N:ℝ):=le_trans (by linarith [show 0≤A/(δ*ε) by positivity]) hN.le
    exact_mod_cast (show (0:ℝ)<(N:ℝ) by linarith)
  have HN:A*(1/(4*δ*(N:ℝ)))<ε/4:=by
    rw [mul_one_div]
    apply (div_lt_iff₀ (by positivity : 0<4*δ*(N:ℝ))).mpr
    have H:= (div_lt_iff₀ (mul_pos hδ hε)).mp (show A/(δ*ε)<(N:ℝ) by linarith)
    nlinarith
  refine ⟨K,R,δ,N,hk,hr,hrk,hδ,hN0,?_⟩
  change A*(δ+1/(4*δ*(N:ℝ)))+_+_<ε
  rw [mul_add]
  linarith

/-- All bounded Lipschitz tests of the actual normalized grid increments
possess a limit, proved by compact sine-Bernstein Fourier approximation
and native finite-word tail estimates. No measure existence assertion
or abstract convergence theorem is used. -/
theorem rd_actual_grid_bounded_lipschitz_limit (d T:ℝ)(hd:0≤d)(hT:0≤T)(r:ℕ)(hr:0<r)
    (f:List ℝ→ℝ)(M:ℝ)(hM:0≤M)(hf:∀ xs,xs.length=r→0≤f xs ∧ f xs≤1)
    (hLip:∀ xs ys:List ℝ,xs.length=r→ys.length=r→|f xs-f ys|≤M*rdListDistance xs ys):
    ∃ z:ℂ,Tendsto (fun n=>rdComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))) atTop (𝓝 z):=by
  let u:=fun n=>rdComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))
  have hC:CauchySeq u:=by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let C:=(r:ℝ)*(64*(1+2*(2*d+1))^2*(T/(r:ℝ))^2)
    have hC0:0≤C:=by dsimp [C];positivity
    obtain ⟨K,R,δ,N,hK,hR,hRK,hδ,hN,herr⟩:=rd_compact_fourier_error_parameters r M C (ε/4) hM hC0 (by positivity)
    let v:=fun n=>rdComplexGridExpectation n d T r (fun xs=>(rdSineBernsteinApprox r N K f xs:ℂ))
    obtain ⟨z,hz⟩:=rd_complex_grid_representable_limit d T hd hT r hr _ (rd_sine_bernstein_fourier r N K f)
    have hV:CauchySeq v:=hz.cauchySeq
    obtain ⟨J,hJ⟩:=Metric.cauchySeq_iff.mp hV (ε/4) (by positivity)
    refine ⟨max J 1,?_⟩
    intro m hm n hn
    have hE (j:ℕ)(hj:1≤j):dist (v j) (u j)<ε/4:=by
      rw [dist_eq_norm]
      have H:=rd_actual_grid_compact_approximation_error j hj d T hd hT r N hr hN K R M δ hK hR hRK hM hδ f hf hLip
      refine H.trans_lt ?_
      convert herr using 1
      dsimp [C]
      ring
    have H1:=hE m (le_trans (le_max_right ..) hm)
    have H2:=hE n (le_trans (le_max_right ..) hn)
    have H3:=hJ m (le_trans (le_max_left ..) hm) n (le_trans (le_max_left ..) hn)
    have H4:=dist_triangle (u m) (v m) (u n)
    have H5:=dist_triangle (v m) (v n) (u n)
    rw [dist_comm (u m) (v m)] at H4
    linarith
  exact cauchySeq_tendsto_of_complete hC

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_actual_grid_bounded_lipschitz_limit
