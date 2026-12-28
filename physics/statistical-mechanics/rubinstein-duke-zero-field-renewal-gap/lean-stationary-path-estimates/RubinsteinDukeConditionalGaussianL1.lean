import RubinsteinDukeStationaryGaussianCharacteristic
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

noncomputable def rdConditionalCurrentCharacteristic (n:ℕ)(d θ:ℝ)(k:ℕ)(S:Finset (Fin (n+1))):ℂ:=
    rdComplexWordExpectation n d k (rdNativeWordCharacteristic d θ S)

noncomputable def rdConditionalCompensatedCharacteristic (n:ℕ)(d θ:ℝ)(k:ℕ)(S:Finset (Fin (n+1))):ℂ:=
    rdComplexWordExpectation n d k (rdNativeWordCompensatedCharacteristic d θ S)

theorem rd_stationary_conditional_characteristic_remove_bracket_L1_bound (n:ℕ)(hn:1≤n)(d θ T T₀ ε δ:ℝ)
    (hd:0≤d)(hT:0≤T)(hT₀:0≤T₀)(hε:0≤ε)(hδ:0≤δ)
    (hsmall:(θ^2/2)*(ε+2*δ)≤1)(k:ℕ)
    (hk:(k:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*T₀)
    (hclock:|(k:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)-T|≤δ):
    rdExpectation (occDensity d) (fun S=>
      ‖rdConditionalCompensatedCharacteristic n d θ k S-
        Complex.exp ((θ^2/2*(2*occDensity d*(1-occDensity d)*T):ℝ):ℂ)*
          rdConditionalCurrentCharacteristic n d θ k S‖)≤
      2*Real.exp (θ^2/2*(2*occDensity d*(1-occDensity d)*T))*(θ^2/2)*(ε+2*δ)+
      (Real.exp (θ^2/2*(4*(1+2*(2*d+1))*T₀))+
        Real.exp (θ^2/2*(2*occDensity d*(1-occDensity d)*T)))*
        rdStationaryUniformPrefixBracketDeviation n d ε k:=by
  let q:=θ^2/2
  let χ:=2*occDensity d*(1-occDensity d)
  let v:=χ*T
  let Bmax:=4*(1+2*(2*d+1))*T₀
  let D:=2*Real.exp (q*v)*q*(ε+2*δ)
  let M:=Real.exp (q*Bmax)+Real.exp (q*v)
  have hq:0≤q:=by unfold q;positivity
  have hρ:=rdOccDensity_interval d hd
  have hχ:0≤χ:=mul_nonneg (mul_nonneg (by norm_num) hρ.1) (sub_nonneg.mpr hρ.2)
  have hχ2:χ≤2:=by unfold χ;nlinarith [sq_nonneg (occDensity d),hρ.1,hρ.2]
  have hD:0≤D:=by unfold D;positivity
  let F:=rdNativeWordCompensatedCharacteristic (n:=n) d θ
  let G:=fun (S:Finset (Fin (n+1))) (as:List (RDAttempt n))=>Complex.exp ((q*v:ℝ):ℂ)*rdNativeWordCharacteristic d θ S as
  have H:∀ S:Finset (Fin (n+1)),∀ as:List (RDAttempt n),as.length=k →
      ‖F S as-G S as‖≤D+M*rdUniformPrefixBracketDeviation n d ε S as:=by
    intro S as hlen
    let B:=rdNativeScaledWordBracket d S as
    have hB:=rd_native_scaled_word_bracket_cubic_bound n hn d T₀ hd hT₀ S as (by simpa [hlen] using hk)
    change 0≤B ∧ B≤Bmax at hB
    have Hnorm:‖F S as-G S as‖=
      ‖Complex.exp ((q*B:ℝ):ℂ)-Complex.exp ((q*v:ℝ):ℂ)‖:=by
      change ‖Complex.exp ((q*B:ℝ):ℂ)*rdNativeWordCharacteristic d θ S as-
        Complex.exp ((q*v:ℝ):ℂ)*rdNativeWordCharacteristic d θ S as‖=_
      rw [←sub_mul,norm_mul]
      unfold rdNativeWordCharacteristic
      rw [Complex.norm_exp_ofReal_mul_I,mul_one]
    rw [Hnorm]
    by_cases Hbad:∃ j:ℕ,j≤as.length ∧ ε <
        |rdNativeWordBracket d S (as.take j)/(rdLength n)^2-
          (j:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)*χ|
    · have hM:‖Complex.exp ((q*B:ℝ):ℂ)-Complex.exp ((q*v:ℝ):ℂ)‖≤M:=by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_exp,Complex.ofReal_re,Complex.norm_exp,Complex.ofReal_re]
        exact add_le_add_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hB.2 hq)) _
      unfold rdUniformPrefixBracketDeviation
      change _≤D+M*(if ∃ j:ℕ,j≤as.length ∧ ε <
        |rdNativeWordBracket d S (as.take j)/(rdLength n)^2-
          (j:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)*χ| then 1 else 0)
      rw [if_pos Hbad,mul_one]
      exact hM.trans (by linarith)
    · have Hgood:|B-(k:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)*χ|≤ε:=by
        by_contra Hgt
        have Ha:ε < |B-(k:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)*χ|:=lt_of_not_ge Hgt
        apply Hbad
        refine ⟨k,by omega,?_⟩
        rw [List.take_of_length_le (by omega)]
        exact Ha
      have HV:|B-v|≤ε+2*δ:=by
        rw [show B-v=(B-(k:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)*χ)+
          ((k:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)-T)*χ by unfold v;ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_nonneg hχ]
        linarith [add_le_add Hgood (mul_le_mul hclock hχ2 hχ (by positivity : 0≤δ))]
      unfold rdUniformPrefixBracketDeviation
      change _≤D+M*(if ∃ j:ℕ,j≤as.length ∧ ε <
        |rdNativeWordBracket d S (as.take j)/(rdLength n)^2-
          (j:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)*χ| then 1 else 0)
      rw [if_neg Hbad,mul_zero,add_zero]
      exact rd_exp_real_bracket_difference q B v (ε+2*δ) hq (by positivity) hsmall HV
  have HE:∀ S:Finset (Fin (n+1)),
      rdAttemptWordExpectation n d k (fun as=>‖F S as-G S as‖)≤
        D+M*rdAttemptWordExpectation n d k (rdUniformPrefixBracketDeviation n d ε S):=by
    intro S
    have HH:=rd_attempt_word_expectation_mono_length n d hd k _ _ (H S)
    rwa [rd_attempt_word_expectation_add,rd_attempt_word_expectation_constant n d hd,rd_attempt_word_expectation_smul] at HH
  have HH:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 _
    ((fun _=>D)+M • (fun S=>rdAttemptWordExpectation n d k (rdUniformPrefixBracketDeviation n d ε S))) HE
  have hED:rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>D)=D:=by
    rw [show (fun _:Finset (Fin (n+1))=>D)=D • (fun _:Finset (Fin (n+1))=>(1:ℝ)) by funext S;simp]
    rw [map_smul,smul_eq_mul,rdExpectation_one,mul_one]
  rw [map_add,map_smul,smul_eq_mul,hED] at HH
  have Hlocal:∀ S:Finset (Fin (n+1)),
      ‖rdConditionalCompensatedCharacteristic n d θ k S-
        Complex.exp ((q*v:ℝ):ℂ)*rdConditionalCurrentCharacteristic n d θ k S‖≤
        rdAttemptWordExpectation n d k (fun as=>‖F S as-G S as‖):=by
    intro S
    have Hnorm:=rd_complex_word_norm_diff n d hd k (F S) (G S)
    have HG:rdComplexWordExpectation n d k (G S)=
      Complex.exp ((q*v:ℝ):ℂ)*rdConditionalCurrentCharacteristic n d θ k S:=
        rd_complex_word_expectation_smul n d k _ _
    rw [HG] at Hnorm
    exact Hnorm
  exact (rdExpectation_mono (occDensity d) hρ.1 hρ.2 _ _ Hlocal).trans HH


/-- Stronger marginal convergence: conditional characteristic function
given the starting occupation approaches the Gaussian value in L¹ of
the actual stationary product law. -/
theorem rd_stationary_conditional_current_gaussian_L1_limit (d θ T:ℝ)(hd:0≤d)(hT:0≤T)
    (k:ℕ→ℕ)
    (hclock:Tendsto (fun n:ℕ=>(k n:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)) atTop (𝓝 T)):
    Tendsto (fun n:ℕ=>rdExpectation (occDensity d) (fun S=>
      ‖rdConditionalCurrentCharacteristic n d θ (k n) S-
        Complex.exp (-((θ^2/2*(2*occDensity d*(1-occDensity d)*T):ℝ):ℂ))‖)) atTop (𝓝 0):=by
  let q:=θ^2/2
  let χ:=2*occDensity d*(1-occDensity d)
  let v:=χ*T
  let T₀:=T+1
  let C:=1+2*(2*d+1)
  let M:=Real.exp (q*(4*C*T₀))+Real.exp (q*v)
  have hq:0≤q:=by unfold q;positivity
  have hT₀:0≤T₀:=by unfold T₀;linarith
  have hM:0<M:=add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hk:∀ᶠ n:ℕ in atTop,(k n:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*T₀:=by
    have H:=Metric.tendsto_nhds.mp hclock 1 (by norm_num)
    filter_upwards [H] with n Hn
    rw [Real.dist_eq] at Hn
    have hu: (k n:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)≤T₀:=by
      have h:=(abs_lt.mp Hn).2
      dsimp [T₀];linarith
    simpa [mul_comm T₀] using (div_le_iff₀ (mul_pos (rdAttemptTotalRate_pos n d hd) (pow_pos (rd_length_pos n) _))).mp hu
  have Hdiff:Tendsto (fun n:ℕ=>rdExpectation (occDensity d) (fun S=>
      ‖rdConditionalCompensatedCharacteristic n d θ (k n) S-
        Complex.exp ((q*v:ℝ):ℂ)*rdConditionalCurrentCharacteristic n d θ (k n) S‖)) atTop (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro ζ hζ
    let ε:=min 1 (min (1/(3*(q+1))) (ζ/(12*(q+1)*Real.exp (q*v))))
    have hε:0<ε:=lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hε1:ε≤1/(3*(q+1)):=le_trans (min_le_right _ _) (min_le_left _ _)
    have hε2:ε≤ζ/(12*(q+1)*Real.exp (q*v)):=le_trans (min_le_right _ _) (min_le_right _ _)
    have hsmall:q*(ε+2*ε)≤1:=by
      have H:ε*(3*(q+1))≤1:=(le_div_iff₀ (by positivity)).mp hε1
      nlinarith [mul_nonneg hε.le (show 0≤(3:ℝ) by norm_num)]
    have hD:2*Real.exp (q*v)*q*(ε+2*ε)≤ζ/2:=by
      have H:ε*(12*(q+1)*Real.exp (q*v))≤ζ:=(le_div_iff₀ (by positivity)).mp hε2
      have H2:0≤ε*Real.exp (q*v):=by positivity
      nlinarith only [H,H2]
    have Hbr:=rd_stationary_uniform_prefix_bracket_limit d T₀ ε hd hT₀ hε k hk
    have HbrEvent:=Metric.tendsto_nhds.mp Hbr (ζ/(2*M)) (by positivity)
    have Hclock:=Metric.tendsto_nhds.mp hclock ε hε
    filter_upwards [HbrEvent,Hclock,hk,eventually_ge_atTop (1:ℕ)] with n hbr hc hkn hn
    rw [Real.dist_eq,sub_zero] at hbr
    rw [Real.dist_eq] at hc
    have hnonneg:0≤rdExpectation (occDensity d) (fun S=>
      ‖rdConditionalCompensatedCharacteristic n d θ (k n) S-
        Complex.exp ((q*v:ℝ):ℂ)*rdConditionalCurrentCharacteristic n d θ (k n) S‖):=by
      have hrho:=rdOccDensity_interval d hd
      have H:=rdExpectation_mono (occDensity d) hrho.1 hrho.2 (fun _=>0)
        (fun S:Finset (Fin (n+1))=>‖rdConditionalCompensatedCharacteristic n d θ (k n) S-Complex.exp ((q*v:ℝ):ℂ)*rdConditionalCurrentCharacteristic n d θ (k n) S‖) (fun _=>norm_nonneg _)
      have hz:rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>0)=0:=map_zero _
      rwa [hz] at H
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hnonneg]
    have H:=rd_stationary_conditional_characteristic_remove_bracket_L1_bound n hn d θ T T₀ ε ε hd hT hT₀
      hε.le hε.le hsmall (k n) hkn hc.le
    have hP:M*rdStationaryUniformPrefixBracketDeviation n d ε (k n)<ζ/2:=by
      have H2:rdStationaryUniformPrefixBracketDeviation n d ε (k n)<ζ/(2*M):=
        (le_abs_self _).trans_lt hbr
      calc
        _<M*(ζ/(2*M)):=mul_lt_mul_of_pos_left H2 hM
        _=_:=by field_simp [hM.ne']
    exact H.trans_lt (by dsimp [q,χ,v,C,M] at hD hP;linarith)
  have Hcomp:Tendsto (fun n:ℕ=>rdExpectation (occDensity d) (fun S=>
      ‖rdConditionalCompensatedCharacteristic n d θ (k n) S-1‖)) atTop (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro ζ hζ
    have H:=rd_compensated_characteristic_cubic_limit d θ T₀ hd hT₀ k hk (ζ/2) (by positivity)
    filter_upwards [H] with n hn
    have hρ:=rdOccDensity_interval d hd
    let F:=fun S:Finset (Fin (n+1))=>‖rdConditionalCompensatedCharacteristic n d θ (k n) S-1‖
    have HF:∀ S,F S≤ζ/2:=by
      intro S
      unfold F rdConditionalCompensatedCharacteristic
      change ‖rdComplexWordExpectation n d (k n) (fun as=>rdNativeWordCompensatedCharacteristic d θ S as)-1‖≤_
      simp_rw [rd_native_word_compensated_terminal,←rd_complex_current_iter_word]
      exact (hn S).le
    have hHi:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 F (fun _=>ζ/2) HF
    have hLo:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 (fun _=>0) F (fun _=>norm_nonneg _)
    have hz:rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>0)=0:=map_zero _
    rw [hz] at hLo
    have Hc:rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>ζ/2)=ζ/2:=by
      rw [show (fun _:Finset (Fin (n+1))=>ζ/2)= (ζ/2) • (fun _:Finset (Fin (n+1))=>(1:ℝ)) by funext S;simp]
      rw [map_smul,smul_eq_mul,rdExpectation_one,mul_one]
    rw [Hc] at hHi
    change |rdExpectation (occDensity d) F-0|<ζ
    rw [sub_zero,abs_of_nonneg hLo]
    exact hHi.trans_lt (by linarith)
  have Hsum:=Hdiff.add Hcomp
  simp only [add_zero] at Hsum
  apply squeeze_zero' _ _ Hsum
  · filter_upwards with n
    have hρ:=rdOccDensity_interval d hd
    have H:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 (fun _=>0)
      (fun S:Finset (Fin (n+1))=>‖rdConditionalCurrentCharacteristic n d θ (k n) S-Complex.exp (-((q*v:ℝ):ℂ))‖) (fun _=>norm_nonneg _)
    have hz:rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>0)=0:=map_zero _
    rwa [hz] at H
  · filter_upwards with n
    let F:=fun S:Finset (Fin (n+1))=>rdConditionalCurrentCharacteristic n d θ (k n) S
    let G:=fun S:Finset (Fin (n+1))=>rdConditionalCompensatedCharacteristic n d θ (k n) S
    let a:=Complex.exp ((q*v:ℝ):ℂ)
    let c:=Complex.exp (-((q*v:ℝ):ℂ))
    have hca:c*a=1:=by unfold c a;rw [←Complex.exp_add,neg_add_cancel,Complex.exp_zero]
    have hc:‖c‖≤1:=by
      have hrho:=rdOccDensity_interval d hd
      have hv:0≤v:=by unfold v χ;exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hrho.1) (sub_nonneg.mpr hrho.2)) hT
      unfold c
      rw [Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,←Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hq hv))
    have H:∀ S:Finset (Fin (n+1)),‖F S-c‖≤‖G S-a*F S‖+‖G S-1‖:=by
      intro S
      have E:F S-c=c*(a*F S-1):=by rw [mul_sub,mul_one,←mul_assoc,hca,one_mul]
      rw [E,norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
      rw [show a*F S-1=(a*F S-G S)+(G S-1) by ring]
      simpa only [norm_sub_rev (a*F S) (G S)] using norm_add_le (a*F S-G S) (G S-1)
    have hρ:=rdOccDensity_interval d hd
    have HH:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 _ _ H
    change (∑ S:Finset (Fin (n+1)),rdProductWeight (occDensity d) S*‖F S-c‖)≤
      (∑ S:Finset (Fin (n+1)),rdProductWeight (occDensity d) S*(‖G S-a*F S‖+‖G S-1‖)) at HH
    change (∑ S:Finset (Fin (n+1)),rdProductWeight (occDensity d) S*‖F S-c‖)≤_
    change _≤(∑ S:Finset (Fin (n+1)),rdProductWeight (occDensity d) S*‖G S-a*F S‖)+
      (∑ S:Finset (Fin (n+1)),rdProductWeight (occDensity d) S*‖G S-1‖)
    simpa only [mul_add,Finset.sum_add_distrib] using HH

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_stationary_conditional_characteristic_remove_bracket_L1_bound

#print axioms RubinsteinDuke.rd_stationary_conditional_current_gaussian_L1_limit
