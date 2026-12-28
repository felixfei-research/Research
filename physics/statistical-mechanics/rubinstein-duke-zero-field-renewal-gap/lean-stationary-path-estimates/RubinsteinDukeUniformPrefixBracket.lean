import RubinsteinDukeNativeBracketLimit
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_native_word_not_hit_take {n:ℕ}(bad:Finset (Fin (n+1))→Prop)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n))(j:ℕ)
    (h:¬rdWordHit bad S as):¬rdWordHit bad S (as.take j):=by
  induction as generalizing S j with
  | nil=>simpa using h
  | cons a as ih=>
    cases j with
    | zero=>exact (not_or.mp h).1
    | succ j=>
      simp only [List.take_succ_cons,rdWordHit,not_or] at *
      exact ⟨h.1,ih _ _ h.2⟩

/-- Uniform all-prefix predictable bracket control in normalized
attempt-index time, on the actual good native word. -/
theorem rd_actual_all_prefix_bracket_error (n:ℕ)(hn:1≤n)(d ε T:ℝ)
    (hd:0≤d)(hε:0≤ε)(hT:0≤T)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n))
    (h:¬rdWordHit (rdBadConfiguration n d ε) S as)
    (hcount:(as.length:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*T)
    (j:ℕ)(hj:j≤as.length):
    |rdNativeWordBracket d S (as.take j)/(rdLength n)^2-
      (j:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)*(2*occDensity d*(1-occDensity d))|≤
      T*(2*ε+4/rdLength n):=by
  have hA:0<rdAttemptTotalRate n d*(rdLength n)^3:=
    mul_pos (rdAttemptTotalRate_pos n d hd) (pow_pos (rd_length_pos n) _)
  have H:=rd_actual_word_bracket_good_error n hn d ε hd hε S (as.take j)
    (rd_native_word_not_hit_take _ S as j h)
  simp only [List.length_take,min_eq_left hj] at H
  have hJ:(j:ℝ)≤(as.length:ℝ):=by exact_mod_cast hj
  have hu:(j:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)≤T:=
    (div_le_iff₀ hA).mpr (by linarith)
  exact H.trans (mul_le_mul_of_nonneg_right hu (add_nonneg (by positivity) (div_nonneg (by norm_num) (rd_length_pos n).le)))

noncomputable def rdUniformPrefixBracketDeviation (n:ℕ)(d η:ℝ)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n)):ℝ:=
    if ∃ j:ℕ,j≤as.length ∧ η <
      |rdNativeWordBracket d S (as.take j)/(rdLength n)^2-
      (j:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)*(2*occDensity d*(1-occDensity d))| then 1 else 0

theorem rd_uniform_prefix_bracket_deviation_bounds (n:ℕ)(d η:ℝ)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    0≤rdUniformPrefixBracketDeviation n d η S as ∧ rdUniformPrefixBracketDeviation n d η S as≤1:=by
  unfold rdUniformPrefixBracketDeviation
  split_ifs <;> norm_num

theorem rd_uniform_prefix_bracket_word_bound (n:ℕ)(hn:1≤n)(d ε T η:ℝ)
    (hd:0≤d)(hε:0≤ε)(hT:0≤T)(hη:T*(2*ε+4/rdLength n)≤η)
    (k:ℕ)(hk:(k:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*T)
    (S:Finset (Fin (n+1))):
    rdAttemptWordExpectation n d k (rdUniformPrefixBracketDeviation n d η S)≤
      rdHitProbability n d (rdBadConfiguration n d ε) k S:=by
  let B:=fun as:List (RDAttempt n)=>if rdWordHit (rdBadConfiguration n d ε) S as then (1:ℝ) else 0
  have H:∀ as:List (RDAttempt n),as.length=k → rdUniformPrefixBracketDeviation n d η S as≤B as:=by
    intro as has
    by_cases hb:rdWordHit (rdBadConfiguration n d ε) S as
    · simp only [B,hb,if_true]
      exact (rd_uniform_prefix_bracket_deviation_bounds n d η S as).2
    · have hno:¬∃ j:ℕ,j≤as.length ∧ η <
        |rdNativeWordBracket d S (as.take j)/(rdLength n)^2-
        (j:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)*(2*occDensity d*(1-occDensity d))|:=by
        rintro ⟨j,hj,hbad⟩
        have H:=rd_actual_all_prefix_bracket_error n hn d ε T hd hε hT S as hb (by simpa [has] using hk) j hj
        exact (not_lt.mpr (H.trans hη)) hbad
      simp [rdUniformPrefixBracketDeviation,hno,B,hb]
  have HH:=rd_attempt_word_expectation_mono_length n d hd k _ _ H
  have hB:rdAttemptWordExpectation n d k B=rdHitProbability n d (rdBadConfiguration n d ε) k S:=
    rd_word_hit_probability_exact n d hd _ k S
  exact HH.trans_eq hB

noncomputable def rdStationaryUniformPrefixBracketDeviation (n:ℕ)(d η:ℝ)(k:ℕ):ℝ:=
    rdExpectation (occDensity d) (fun S=>rdAttemptWordExpectation n d k (rdUniformPrefixBracketDeviation n d η S))

theorem rd_stationary_uniform_prefix_bracket_bound (n:ℕ)(hn:1≤n)(d ε T η:ℝ)
    (hd:0≤d)(hε:0<ε)(hT:0≤T)(hη:T*(2*ε+4/rdLength n)≤η)
    (k:ℕ)(hk:(k:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*T):
    0≤rdStationaryUniformPrefixBracketDeviation n d η k ∧
    rdStationaryUniformPrefixBracketDeviation n d η k≤
      ((k:ℝ)+1)*6*Real.exp (-(rdConcentrationParameter ε*ε/4)*rdLength n):=by
  have hρ:=rdOccDensity_interval d hd
  let F:=fun S=>rdAttemptWordExpectation n d k (rdUniformPrefixBracketDeviation n d η S)
  have hlo:rdExpectation (occDensity d) (fun _=>0)≤rdExpectation (occDensity d) F:=
    rdExpectation_mono (occDensity d) hρ.1 hρ.2 _ F
      (fun S=>(rd_attempt_word_expectation_bounds n d hd k _ (rd_uniform_prefix_bracket_deviation_bounds n d η S)).1)
  have hzero:rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>0)=0:=map_zero _
  rw [hzero] at hlo
  refine ⟨hlo,?_⟩
  have hhi:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 F
    (rdHitProbability n d (rdBadConfiguration n d ε) k)
    (rd_uniform_prefix_bracket_word_bound n hn d ε T η hd hε.le hT hη k hk)
  have H:=rd_stationary_hit_probability_bound n d hd (rdBadConfiguration n d ε) k
  have HC:=rd_one_time_actual_concentration n hn d ε hd hε
  change rdExpectation (occDensity d) F≤_
  refine hhi.trans (H.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [rdLength] using HC) (by positivity)

/-- Uniform predictable bracket convergence in probability over
all prefixes of any deterministic attempt horizon bounded by cubic
physical time T. No joint Poisson process or functional limit asserted. -/
theorem rd_stationary_uniform_prefix_bracket_limit (d T η:ℝ)(hd:0≤d)(hT:0≤T)(hη:0<η)
    (k:ℕ→ℕ)(hk:∀ᶠ n:ℕ in atTop,(k n:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*T):
    Tendsto (fun n:ℕ=>rdStationaryUniformPrefixBracketDeviation n d η (k n)) atTop (𝓝 0):=by
  let ε:=η/(8*(T+1))
  have hε:0<ε:=by positivity
  have hTE:T*(2*ε)≤η/4:=by
    have h1:T*(2*ε)≤(T+1)*(2*ε):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2:(T+1)*(2*ε)=η/4:=by dsimp [ε];field_simp [show T+1≠0 by positivity];ring
    exact h1.trans_eq h2
  let c:=rdConcentrationParameter ε*ε/4
  let C:=6*(1+(1+2*(2*d+1))*T)
  have hc:0<c:=by
    have h:=rdConcentrationParameter_pos ε hε
    unfold c
    positivity
  have hlen:Tendsto (fun n:ℕ=>rdLength n) atTop atTop:=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hsmall:Tendsto (fun n:ℕ=>4*T/rdLength n) atTop (𝓝 0):=by
    have hh:=tendsto_inv_atTop_zero.comp hlen
    simpa [div_eq_mul_inv] using hh.const_mul (4*T)
  have hsmallEvent:=Metric.tendsto_nhds.mp hsmall (η/2) (by positivity)
  have hbound:Tendsto (fun n:ℕ=>C*(rdLength n)^4*Real.exp (-c*rdLength n)) atTop (𝓝 0):=by
    have hcn:Tendsto (fun n:ℕ=>c*rdLength n) atTop atTop:=hlen.const_mul_atTop hc
    have hh:=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hcn
    have hh':=hh.const_mul (C/c^4)
    rw [mul_zero] at hh'
    apply hh'.congr
    intro n
    change C/c^4*((c*rdLength n)^4*Real.exp (-(c*rdLength n)))=
        C*(rdLength n)^4*Real.exp (-c*rdLength n)
    rw [show -(c*rdLength n)=-c*rdLength n by ring]
    field_simp
  have hall:∀ᶠ n:ℕ in atTop,0≤rdStationaryUniformPrefixBracketDeviation n d η (k n) ∧
      rdStationaryUniformPrefixBracketDeviation n d η (k n)≤
        C*(rdLength n)^4*Real.exp (-c*rdLength n):=by
    filter_upwards [hk,hsmallEvent,eventually_ge_atTop (1:ℕ)] with n hkn he hn
    rw [Real.dist_eq,sub_zero] at he
    have he':4*T/rdLength n<η/2:=(le_abs_self _).trans_lt he
    have hηn:T*(2*ε+4/rdLength n)≤η:=by
      rw [mul_add,show T*(4/rdLength n)=4*T/rdLength n by ring]
      linarith
    have H:=rd_stationary_uniform_prefix_bracket_bound n hn d ε T η hd hε hT hηn (k n) hkn
    refine ⟨H.1,H.2.trans ?_⟩
    let L:=rdLength n
    have hL:1≤L:=by unfold L rdLength;simp
    have hL':0≤L:=by linarith
    have hrate:rdAttemptTotalRate n d≤(1+2*(2*d+1))*L:=by
      unfold rdAttemptTotalRate L rdLength
      nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) hd]
    have hp:1+rdAttemptTotalRate n d*(L^3*T)≤(1+(1+2*(2*d+1))*T)*L^4:=by
      have H:=mul_le_mul_of_nonneg_right hrate (mul_nonneg (pow_nonneg hL' 3) hT)
      have hL4:1≤L^4:=one_le_pow₀ hL
      nlinarith only [H,hL4]
    change ((k n:ℝ)+1)*6*Real.exp (-c*L)≤
      (6*(1+(1+2*(2*d+1))*T))*L^4*Real.exp (-c*L)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    nlinarith only [hkn,hp]
  exact squeeze_zero' (hall.mono (fun _ h=>h.1)) (hall.mono (fun _ h=>h.2)) hbound


end RubinsteinDuke
#print axioms RubinsteinDuke.rd_native_word_not_hit_take
#print axioms RubinsteinDuke.rd_actual_all_prefix_bracket_error
#print axioms RubinsteinDuke.rd_stationary_uniform_prefix_bracket_bound

#print axioms RubinsteinDuke.rd_stationary_uniform_prefix_bracket_limit
