import RubinsteinDukeCharacteristicBracketRemoval
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_stationary_characteristic_remove_bracket_bound (n:ℕ)(hn:1≤n)(d θ T T₀ ε δ:ℝ)
    (hd:0≤d)(hT:0≤T)(hT₀:0≤T₀)(hε:0≤ε)(hδ:0≤δ)
    (hsmall:(θ^2/2)*(ε+2*δ)≤1)(k:ℕ)
    (hk:(k:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*T₀)
    (hclock:|(k:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)-T|≤δ):
    ‖rdStationaryCompensatedCharacteristic n d θ k-
       Complex.exp ((θ^2/2*(2*occDensity d*(1-occDensity d)*T):ℝ):ℂ)*
        rdStationaryCurrentCharacteristic n d θ k‖≤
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
  have Hnorm:=rd_complex_stationary_word_norm_diff n d hd k F G
  have HG:rdComplexStationaryWordExpectation n d k G=
    Complex.exp ((q*v:ℝ):ℂ)*rdStationaryCurrentCharacteristic n d θ k:=
      rd_complex_stationary_word_smul n d k _ _
  rw [HG] at Hnorm
  exact Hnorm.trans HH

/-- Actual stationary terminal weighted current at a deterministic
attempt count with cubic-clock normalization has the Gaussian
characteristic function limit. This is a marginal limit, not yet a
multi-time or functional convergence theorem. -/
theorem rd_stationary_current_gaussian_characteristic_limit (d θ T:ℝ)(hd:0≤d)(hT:0≤T)
    (k:ℕ→ℕ)
    (hclock:Tendsto (fun n:ℕ=>(k n:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)) atTop (𝓝 T)):
    Tendsto (fun n:ℕ=>rdStationaryCurrentCharacteristic n d θ (k n)) atTop
      (𝓝 (Complex.exp (-((θ^2/2*(2*occDensity d*(1-occDensity d)*T):ℝ):ℂ)))):=by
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
  have Hcomp:=rd_stationary_compensated_characteristic_limit d θ T₀ hd hT₀ k hk
  have Hdiff:Tendsto (fun n:ℕ=>rdStationaryCompensatedCharacteristic n d θ (k n)-
      Complex.exp ((q*v:ℝ):ℂ)*rdStationaryCurrentCharacteristic n d θ (k n)) atTop (𝓝 0):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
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
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    have H:=rd_stationary_characteristic_remove_bracket_bound n hn d θ T T₀ ε ε hd hT hT₀
      hε.le hε.le hsmall (k n) hkn hc.le
    have hP:M*rdStationaryUniformPrefixBracketDeviation n d ε (k n)<ζ/2:=by
      have H2:rdStationaryUniformPrefixBracketDeviation n d ε (k n)<ζ/(2*M):=
        (le_abs_self _).trans_lt hbr
      calc
        _<M*(ζ/(2*M)):=mul_lt_mul_of_pos_left H2 hM
        _=_:=by field_simp [hM.ne']
    exact H.trans_lt (by dsimp [q,χ,v,C,M] at hD hP;linarith)
  have H1:=Hcomp.sub Hdiff
  simp only [sub_zero] at H1
  have H2:Tendsto (fun n:ℕ=>Complex.exp ((q*v:ℝ):ℂ)*rdStationaryCurrentCharacteristic n d θ (k n)) atTop (𝓝 1):=by
    apply H1.congr
    intro n;ring
  have H3:=H2.const_mul (Complex.exp (-((q*v:ℝ):ℂ)))
  rw [mul_one] at H3
  apply H3.congr
  intro n
  rw [←mul_assoc,←Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

noncomputable def rdCubicClockAttemptCount (n:ℕ)(d T:ℝ):ℕ:=
    Nat.floor (rdAttemptTotalRate n d*(rdLength n)^3*T)

theorem rd_actual_cubic_clock_floor_limit (d T:ℝ)(hd:0≤d)(hT:0≤T):
    Tendsto (fun n:ℕ=>(rdCubicClockAttemptCount n d T:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3))
      atTop (𝓝 T):=by
  have hL:Tendsto (fun n:ℕ=>rdLength n) atTop atTop:=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hI:Tendsto (fun n:ℕ=>(rdLength n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hL
  rw [Metric.tendsto_nhds]
  intro ζ hζ
  have H:=Metric.tendsto_nhds.mp hI ζ hζ
  filter_upwards [H] with n hn
  let A:=rdAttemptTotalRate n d*(rdLength n)^3
  have hA:0<A:=mul_pos (rdAttemptTotalRate_pos n d hd) (pow_pos (rd_length_pos n) _)
  have hL1:1≤rdLength n:=by unfold rdLength;linarith [show 0≤(n:ℝ) by positivity]
  have hrate:1≤rdAttemptTotalRate n d:=by unfold rdAttemptTotalRate;linarith [show 0≤(n:ℝ) by positivity]
  have hL3:rdLength n≤(rdLength n)^3:=by
    have H:=one_le_pow₀ hL1 (n:=2)
    nlinarith only [mul_le_mul_of_nonneg_left H (rd_length_pos n).le]
  have Hrate:=mul_le_mul_of_nonneg_right hrate (pow_nonneg (rd_length_pos n).le 3)
  have hAL:rdLength n≤A:=hL3.trans (by simpa [A] using Hrate)
  have hK1:(rdCubicClockAttemptCount n d T:ℝ)≤A*T:=Nat.floor_le (mul_nonneg hA.le hT)
  have hK2:A*T<(rdCubicClockAttemptCount n d T:ℝ)+1:=Nat.lt_floor_add_one _
  have Herror:|(rdCubicClockAttemptCount n d T:ℝ)/A-T|≤1/A:=by
    rw [show (rdCubicClockAttemptCount n d T:ℝ)/A-T=
        ((rdCubicClockAttemptCount n d T:ℝ)-A*T)/A by field_simp [hA.ne'],
      abs_div,abs_of_pos hA]
    apply div_le_div_of_nonneg_right _ hA.le
    rw [abs_le]
    constructor <;> linarith
  rw [Real.dist_eq,sub_zero] at hn
  rw [Real.dist_eq]
  exact Herror.trans_lt ((one_div_le_one_div_of_le (rd_length_pos n) hAL).trans_lt
    (by simpa [one_div] using (le_abs_self _).trans_lt hn))

/-- The explicitly rounded deterministic cubic clock yields the
Gaussian terminal characteristic limit without an external clock premise. -/
theorem rd_actual_cubic_clock_gaussian_characteristic_limit (d θ T:ℝ)(hd:0≤d)(hT:0≤T):
    Tendsto (fun n:ℕ=>rdStationaryCurrentCharacteristic n d θ (rdCubicClockAttemptCount n d T)) atTop
      (𝓝 (Complex.exp (-((θ^2/2*(2*occDensity d*(1-occDensity d)*T):ℝ):ℂ)))):=
  rd_stationary_current_gaussian_characteristic_limit d θ T hd hT
    (fun n=>rdCubicClockAttemptCount n d T) (rd_actual_cubic_clock_floor_limit d T hd hT)


end RubinsteinDuke
#print axioms RubinsteinDuke.rd_stationary_characteristic_remove_bracket_bound
#print axioms RubinsteinDuke.rd_stationary_current_gaussian_characteristic_limit

#print axioms RubinsteinDuke.rd_actual_cubic_clock_floor_limit
#print axioms RubinsteinDuke.rd_actual_cubic_clock_gaussian_characteristic_limit
