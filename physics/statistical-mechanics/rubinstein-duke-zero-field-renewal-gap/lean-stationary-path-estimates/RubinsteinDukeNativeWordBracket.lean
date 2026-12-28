import RubinsteinDukePoissonCurrentMoments
open Finset
namespace RubinsteinDuke

noncomputable def rdNativeWordBracket {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1))):
    List (RDAttempt n)→ℝ
 | []=>0
 | a::as=>rdBracketDensity n d S/rdAttemptTotalRate n d+
    rdNativeWordBracket d (rdAttemptNext S a) as

theorem rd_augmented_word_bracket {n:ℕ}(d:ℝ)(X:RDCurrentState n)(as:List (RDAttempt n)):
    (rdAugmentedWordEnd d X as).quadraticCompensator=
      X.quadraticCompensator+rdNativeWordBracket d X.occupation as:=by
  induction as generalizing X with
  | nil=>simp [rdAugmentedWordEnd,rdNativeWordBracket]
  | cons a as ih=>
    simp only [rdAugmentedWordEnd,ih,rdAttemptCurrentNext,rdNativeWordBracket]
    ring

theorem rd_actual_good_state_scaled_bracket (n:ℕ)(hn:1≤n)(d ε:ℝ)(hd:0≤d)(hε:0≤ε)
    (S:Finset (Fin (n+1)))(h:¬rdBadConfiguration n d ε S):
    |rdLength n*rdBracketDensity n d S-2*occDensity d*(1-occDensity d)|≤2*ε+4/rdLength n:=by
  have H:=rdIntegratedScaledBracket_good_path n hn d ε 1 hd hε 1 (fun _=>S) (fun _=>1)
    (fun _=>h) (fun _=>by norm_num) (by norm_num)
  simpa [rdIntegratedScaledBracket,rdLength] using H

/-- The actual discrete predictable quadratic compensation along the
native word, scaled by the physical length squared. -/
theorem rd_actual_word_bracket_good_error (n:ℕ)(hn:1≤n)(d ε:ℝ)(hd:0≤d)(hε:0≤ε)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n))
    (h:¬rdWordHit (rdBadConfiguration n d ε) S as):
    |rdNativeWordBracket d S as/(rdLength n)^2-
       (as.length:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)*
        (2*occDensity d*(1-occDensity d))|≤
      (as.length:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)*(2*ε+4/rdLength n):=by
  let L:=rdLength n
  let a:=rdAttemptTotalRate n d
  let χ:=2*occDensity d*(1-occDensity d)
  have hL:0<L:=rd_length_pos n
  have ha:0<a:=rdAttemptTotalRate_pos n d hd
  induction as generalizing S with
  | nil=>simp [rdNativeWordBracket]
  | cons x as ih=>
    have hS:¬rdBadConfiguration n d ε S:=(not_or.mp h).1
    have hTail:¬rdWordHit (rdBadConfiguration n d ε) (rdAttemptNext S x) as:=(not_or.mp h).2
    have HS:=rd_actual_good_state_scaled_bracket n hn d ε hd hε S hS
    change |L*rdBracketDensity n d S-χ|≤2*ε+4/L at HS
    have HH:=ih (rdAttemptNext S x) hTail
    change |rdNativeWordBracket d (rdAttemptNext S x) as/L^2-
      (as.length:ℝ)/(a*L^3)*χ|≤(as.length:ℝ)/(a*L^3)*(2*ε+4/L) at HH
    change |(rdBracketDensity n d S/a+rdNativeWordBracket d (rdAttemptNext S x) as)/L^2-
      ((as.length+1:ℕ):ℝ)/(a*L^3)*χ|≤((as.length+1:ℕ):ℝ)/(a*L^3)*(2*ε+4/L)
    push_cast
    rw [show (rdBracketDensity n d S/a+rdNativeWordBracket d (rdAttemptNext S x) as)/L^2-
      ((as.length:ℝ)+1)/(a*L^3)*χ=
      (L*rdBracketDensity n d S-χ)/(a*L^3)+
      (rdNativeWordBracket d (rdAttemptNext S x) as/L^2-(as.length:ℝ)/(a*L^3)*χ) by
        field_simp [hL.ne',ha.ne'];ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos (mul_pos ha (pow_pos hL _))]
    have HS':|L*rdBracketDensity n d S-χ|/(a*L^3)≤(2*ε+4/L)/(a*L^3):=
      div_le_div_of_nonneg_right HS (mul_pos ha (pow_pos hL _)).le
    calc
      _≤(2*ε+4/L)/(a*L^3)+(as.length:ℝ)/(a*L^3)*(2*ε+4/L):=add_le_add HS' HH
      _=_:=by ring

theorem rd_actual_word_bracket_time_error (n:ℕ)(hn:1≤n)(d ε T δ:ℝ)
    (hd:0≤d)(hε:0≤ε)(hT:0≤T)(hδ:0≤δ)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n))
    (h:¬rdWordHit (rdBadConfiguration n d ε) S as)
    (hcount:|(as.length:ℝ)/(rdAttemptTotalRate n d*(rdLength n)^3)-T|≤δ):
    |rdNativeWordBracket d S as/(rdLength n)^2-2*occDensity d*(1-occDensity d)*T|≤
      (T+δ)*(2*ε+4/rdLength n)+2*δ:=by
  let L:=rdLength n
  let χ:=2*occDensity d*(1-occDensity d)
  let u:=(as.length:ℝ)/(rdAttemptTotalRate n d*L^3)
  have hL:0<L:=rd_length_pos n
  have hρ:=rdOccDensity_interval d hd
  have hχ:0≤χ:=mul_nonneg (mul_nonneg (by norm_num) hρ.1) (sub_nonneg.mpr hρ.2)
  have hχ2:χ≤2:=by unfold χ;nlinarith [sq_nonneg (occDensity d),hρ.1,hρ.2]
  have hU:u≤T+δ:=by have H:=(abs_le.mp hcount).2;change u-T≤δ at H;linarith
  have H:=rd_actual_word_bracket_good_error n hn d ε hd hε S as h
  change |rdNativeWordBracket d S as/L^2-u*χ|≤u*(2*ε+4/L) at H
  change |u-T|≤δ at hcount
  change |rdNativeWordBracket d S as/L^2-χ*T|≤(T+δ)*(2*ε+4/L)+2*δ
  rw [show rdNativeWordBracket d S as/L^2-χ*T=
    (rdNativeWordBracket d S as/L^2-u*χ)+(u-T)*χ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hχ]
  calc
    _≤u*(2*ε+4/L)+δ*χ:=add_le_add H (mul_le_mul_of_nonneg_right hcount hχ)
    _≤(T+δ)*(2*ε+4/L)+δ*2:=add_le_add (mul_le_mul_of_nonneg_right hU (by positivity)) (mul_le_mul_of_nonneg_left hχ2 hδ)
    _=_:=by ring

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_augmented_word_bracket
#print axioms RubinsteinDuke.rd_actual_good_state_scaled_bracket
#print axioms RubinsteinDuke.rd_actual_word_bracket_good_error
#print axioms RubinsteinDuke.rd_actual_word_bracket_time_error
