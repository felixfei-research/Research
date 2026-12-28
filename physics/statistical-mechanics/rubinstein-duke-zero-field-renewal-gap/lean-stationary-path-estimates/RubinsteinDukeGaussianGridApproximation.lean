import RubinsteinDukeGridSurvivalLimit
open Filter
open scoped Topology
namespace RubinsteinDuke

noncomputable def rdGaussianFourierPolynomialValue (d T:ℝ)(r:ℕ)(P:List RDFourierTerm):ℂ:=
    (P.map (fun t=>t.1*rdGaussianJointIncrementFactor d (t.2.map (fun θ=>(θ,T/(r:ℝ)))))).sum

/-- Quantitative identification of the actual grid test limit by explicit
finite Gaussian Fourier moments. This does not rely on a Gaussian measure
or a general convergence theorem for characteristic functions. -/
theorem rd_actual_grid_limit_fourier_approximation (d T:ℝ)(hd:0≤d)(hT:0≤T)
    (r N:ℕ)(hr:0<r)(hN:0<N)(K R M δ:ℝ)(hK:0<K)(hR:0<R)(hRK:R≤K)(hM:0≤M)(hδ:0<δ)
    (f:List ℝ→ℝ)(hf:∀ xs,xs.length=r→0≤f xs ∧ f xs≤1)
    (hLip:∀ xs ys:List ℝ,xs.length=r→ys.length=r→|f xs-f ys|≤M*rdListDistance xs ys)
    (z:ℂ)(hz:Tendsto (fun n=>rdComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))) atTop (𝓝 z))
    (P:List RDFourierTerm)(hP:∀ t∈P,t.2.length=r)
    (hEq:∀ xs:List ℝ,xs.length=r→(rdSineBernsteinApprox r N K f xs:ℂ)=rdFourierSum P xs):
    ‖rdGaussianFourierPolynomialValue d T r P-z‖≤
      (r:ℝ)*(2*K*M)*(δ+1/(4*δ*(N:ℝ)))+(r:ℝ)*M*(R^3/K^2)+
      (r:ℝ)*(64*(1+2*(2*d+1))^2*(T/(r:ℝ))^2/R^4):=by
  let v:=fun n=>rdComplexGridExpectation n d T r (fun xs=>(rdSineBernsteinApprox r N K f xs:ℂ))
  have HV:Tendsto v atTop (𝓝 (rdGaussianFourierPolynomialValue d T r P)):=by
    apply (rd_complex_grid_fourier_sum_limit d T hd hT r hr P hP).congr
    intro n
    unfold rdComplexGridExpectation
    congr 1
    funext S as
    exact (hEq _ (rd_native_grid_increment_length _ _ _ _ _)).symm
  have H: Tendsto (fun n=>‖v n-rdComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))‖) atTop
      (𝓝 ‖rdGaussianFourierPolynomialValue d T r P-z‖):=(HV.sub hz).norm
  apply le_of_tendsto H
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact rd_actual_grid_compact_approximation_error n hn d T hd hT r N hr hN K R M δ hK hR hRK hM hδ f hf hLip

theorem rd_actual_grid_limit_approximable_by_gaussian_fourier (d T:ℝ)(hd:0≤d)(hT:0≤T)(r:ℕ)(hr:0<r)
    (f:List ℝ→ℝ)(M:ℝ)(hM:0≤M)(hf:∀ xs,xs.length=r→0≤f xs ∧ f xs≤1)
    (hLip:∀ xs ys:List ℝ,xs.length=r→ys.length=r→|f xs-f ys|≤M*rdListDistance xs ys)
    (z:ℂ)(hz:Tendsto (fun n=>rdComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))) atTop (𝓝 z))
    (ε:ℝ)(hε:0<ε):
    ∃ K R δ:ℝ,∃ N:ℕ,∃ P:List RDFourierTerm,0<K ∧ 0<R ∧ R≤K ∧ 0<δ ∧ 0<N ∧
      (∀ t∈P,t.2.length=r) ∧
      (∀ xs:List ℝ,xs.length=r→(rdSineBernsteinApprox r N K f xs:ℂ)=rdFourierSum P xs) ∧
      ‖rdGaussianFourierPolynomialValue d T r P-z‖<ε:=by
  let C:=(r:ℝ)*(64*(1+2*(2*d+1))^2*(T/(r:ℝ))^2)
  have hC:0≤C:=by dsimp [C];positivity
  obtain ⟨K,R,δ,N,hK,hR,hRK,hδ,hN,hE⟩:=rd_compact_fourier_error_parameters r M C ε hM hC hε
  obtain ⟨P,hP,hEq⟩:=rd_sine_bernstein_fourier r N K f
  refine ⟨K,R,δ,N,P,hK,hR,hRK,hδ,hN,hP,hEq,?_⟩
  refine (rd_actual_grid_limit_fourier_approximation d T hd hT r N hr hN K R M δ hK hR hRK hM hδ f hf hLip z hz P hP hEq).trans_lt ?_
  convert hE using 1
  dsimp [C]
  ring

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_actual_grid_limit_fourier_approximation
#print axioms RubinsteinDuke.rd_actual_grid_limit_approximable_by_gaussian_fourier
