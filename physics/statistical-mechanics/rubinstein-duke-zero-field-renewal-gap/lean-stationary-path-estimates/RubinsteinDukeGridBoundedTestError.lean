import RubinsteinDukeGridFourierExpectation
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_actual_grid_compact_approximation_error (n:ℕ)(hn:1≤n)(d T:ℝ)(hd:0≤d)(hT:0≤T)
    (r N:ℕ)(hr:0<r)(hN:0<N)(K R M δ:ℝ)(hK:0<K)(hR:0<R)(hRK:R≤K)(hM:0≤M)(hδ:0<δ)
    (f:List ℝ→ℝ)(hf:∀ xs,xs.length=r→0≤f xs ∧ f xs≤1)
    (hLip:∀ xs ys:List ℝ,xs.length=r→ys.length=r→|f xs-f ys|≤M*rdListDistance xs ys):
    ‖rdComplexGridExpectation n d T r (fun xs=>(rdSineBernsteinApprox r N K f xs:ℂ))-
      rdComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))‖≤
      (r:ℝ)*(2*K*M)*(δ+1/(4*δ*(N:ℝ)))+(r:ℝ)*M*(R^3/K^2)+
      (r:ℝ)*(64*(1+2*(2*d+1))^2*(T/(r:ℝ))^2/R^4):=by
  let τ:=T/(r:ℝ)
  let m:=rdCubicClockAttemptCount n d τ
  let e:=(r:ℝ)*(2*K*M)*(δ+1/(4*δ*(N:ℝ)))+(r:ℝ)*M*(R^3/K^2)
  let Q:=(r:ℝ)*(64*(1+2*(2*d+1))^2*τ^2/R^4)
  have he:0≤e:=by dsimp [e];positivity
  have hτ:0≤τ:=div_nonneg hT (Nat.cast_nonneg _)
  have hrate:0≤rdAttemptTotalRate n d:= (rdAttemptTotalRate_pos n d hd).le
  have hm:(m:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*τ:=by
    apply Nat.floor_le
    exact mul_nonneg (mul_nonneg hrate (pow_nonneg (rd_length_pos n).le _)) hτ
  let F:=fun S:Finset (Fin (n+1))=>fun as:List (RDAttempt n)=>rdNativeGridIncrementList d m S as r
  let err:=fun S as=>‖(rdSineBernsteinApprox r N K f (F S as):ℂ)-(f (F S as):ℂ)‖
  have H:=rd_complex_stationary_word_norm_diff n d hd (r*m)
    (fun S as=>(rdSineBernsteinApprox r N K f (F S as):ℂ)) (fun S as=>(f (F S as):ℂ))
  have Hpoint (S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
      err S as≤e+(if rdNativeBlockMaxHit d R m S as r then 1 else 0):=by
    have hlen:(F S as).length=r:=rd_native_grid_increment_length _ _ _ _ _
    change ‖(rdSineBernsteinApprox r N K f (F S as):ℂ)-(f (F S as):ℂ)‖≤_
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    by_cases hh:rdNativeBlockMaxHit d R m S as r
    · rw [if_pos hh]
      have h1:=rd_sine_bernstein_range r N hN K f hf (F S as)
      have h2:=hf (F S as) hlen
      rw [abs_le]
      constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
    · rw [if_neg hh,add_zero]
      exact rd_sine_bernstein_compact_error r N hN K R M δ hK hR.le hRK hM hδ f hLip _ hlen
        (rd_native_grid_nohit_increment_bound d R m r S as hh)
  have HE (S:Finset (Fin (n+1))):rdAttemptWordExpectation n d (r*m) (err S)≤e+Q:=by
    have HH:=rd_attempt_word_expectation_mono n d hd (r*m) (err S) _ (Hpoint S)
    rw [rd_attempt_word_expectation_add,rd_attempt_word_expectation_constant n d hd] at HH
    have HB:=rd_native_cubic_block_max_union_bound n hn d τ R hd hτ hR m r hm S
    exact HH.trans (add_le_add_left HB e)
  have hρ:=rdOccDensity_interval d hd
  have HS:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 _ (fun _=>e+Q) HE
  have hconst:rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>e+Q)=e+Q:=by
    rw [show (fun _:Finset (Fin (n+1))=>e+Q)=(e+Q) • (fun _:Finset (Fin (n+1))=>(1:ℝ)) by funext S;simp,
      map_smul,smul_eq_mul,rdExpectation_one,mul_one]
  rw [hconst] at HS
  exact H.trans HS

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_actual_grid_compact_approximation_error
