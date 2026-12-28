import RubinsteinDukeJointGaussianCharacteristic
open Finset
namespace RubinsteinDuke

theorem rd_weighted_extrema_order {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    (rdWeightedCurrentExtrema d S as).1≤0 ∧ 0≤(rdWeightedCurrentExtrema d S as).2:=by
  cases as <;> simp [rdWeightedCurrentExtrema]

theorem rd_weighted_total_between_extrema {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    (rdWeightedCurrentExtrema d S as).1≤rdWeightedWordTotal d S as ∧
      rdWeightedWordTotal d S as≤(rdWeightedCurrentExtrema d S as).2:=by
  induction as generalizing S with
  | nil=>simp [rdWeightedCurrentExtrema,rdWeightedWordTotal]
  | cons a as ih=>
    have H:=ih (rdAttemptNext S a)
    simp only [rdWeightedCurrentExtrema,rdWeightedWordTotal]
    constructor
    · exact (min_le_right _ _).trans (add_le_add_left H.1 _)
    · exact (add_le_add_left H.2 _).trans (le_max_right _ _)

theorem rd_weighted_extrema_append {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(xs ys:List (RDAttempt n)):
    (rdWeightedCurrentExtrema d S (xs++ys)).1=
      min (rdWeightedCurrentExtrema d S xs).1
        (rdWeightedWordTotal d S xs+(rdWeightedCurrentExtrema d (rdNativeOccupationEnd S xs) ys).1) ∧
    (rdWeightedCurrentExtrema d S (xs++ys)).2=
      max (rdWeightedCurrentExtrema d S xs).2
        (rdWeightedWordTotal d S xs+(rdWeightedCurrentExtrema d (rdNativeOccupationEnd S xs) ys).2):=by
  induction xs generalizing S with
  | nil=>
    have H:=rd_weighted_extrema_order d S ys
    simp [rdWeightedCurrentExtrema,rdWeightedWordTotal,rdNativeOccupationEnd,min_eq_right H.1,max_eq_right H.2]
  | cons a xs ih=>
    have H:=ih (rdAttemptNext S a)
    simp only [List.cons_append,rdWeightedCurrentExtrema,rdWeightedWordTotal,rdNativeOccupationEnd]
    rw [H.1,H.2,←min_add_add_left,←max_add_add_left,←min_assoc,←max_assoc]
    simp [add_assoc]

/-- A genuine no-hit native word keeps its entire weighted extrema,
with the accumulated starting current shift, in the hit band. -/
theorem rd_native_nohit_weighted_extrema_bound {n:ℕ}(d η:ℝ)(X:RDCurrentState n)(as:List (RDAttempt n))
    (h:¬rdCurrentWordHit d η X as):
    |X.current+(rdWeightedCurrentExtrema d X.occupation as).1|≤η*rdLength n ∧
    |X.current+(rdWeightedCurrentExtrema d X.occupation as).2|≤η*rdLength n:=by
  have hL:=rd_length_pos n
  induction as generalizing X with
  | nil=>
    have H:|X.current/rdLength n|≤η:=le_of_not_gt h
    rw [abs_div,abs_of_pos hL,div_le_iff₀ hL] at H
    simpa [rdWeightedCurrentExtrema] using And.intro H H
  | cons a as ih=>
    have h1:|X.current/rdLength n|≤η:=le_of_not_gt (not_or.mp h).1
    rw [abs_div,abs_of_pos hL,div_le_iff₀ hL] at h1
    have H:=ih (rdAttemptCurrentNext d X a) (not_or.mp h).2
    simp only [rdAttemptCurrentNext] at H
    simp only [rdWeightedCurrentExtrema]
    rw [←min_add_add_left,←max_add_add_left,add_zero]
    rw [abs_le] at h1
    have hLo:=abs_le.mp H.1
    have hHi:=abs_le.mp H.2
    rw [abs_le,abs_le]
    constructor
    · constructor
      · exact le_min h1.1 (by simpa [add_assoc] using hLo.1)
      · exact (min_le_left _ _).trans h1.2
    · constructor
      · exact h1.1.trans (le_max_left _ _)
      · exact max_le h1.2 (by simpa [add_assoc] using hHi.2)

/-- Adding a native suffix whose actual scaled current stays within
η of its starting value increases the weighted span by at most 2ηL. -/
theorem rd_weighted_span_append_small_suffix {n:ℕ}(d η:ℝ)(S:Finset (Fin (n+1)))
    (xs ys:List (RDAttempt n))
    (h:¬rdCurrentWordHit d η ⟨rdNativeOccupationEnd S xs,0,0⟩ ys):
    0≤rdWeightedSpan d S (xs++ys)-rdWeightedSpan d S xs ∧
    rdWeightedSpan d S (xs++ys)-rdWeightedSpan d S xs≤2*η*rdLength n:=by
  let T:=rdNativeOccupationEnd S xs
  have H:=rd_native_nohit_weighted_extrema_bound d η (⟨T,0,0⟩:RDCurrentState n) ys h
  simp only [zero_add] at H
  have Hlo:=abs_le.mp H.1
  have Hhi:=abs_le.mp H.2
  have Hx:=rd_weighted_total_between_extrema d S xs
  have Hcat:=rd_weighted_extrema_append d S xs ys
  unfold rdWeightedSpan
  rw [Hcat.1,Hcat.2]
  constructor
  · linarith [min_le_left (rdWeightedCurrentExtrema d S xs).1
      (rdWeightedWordTotal d S xs+(rdWeightedCurrentExtrema d T ys).1),
      le_max_left (rdWeightedCurrentExtrema d S xs).2
      (rdWeightedWordTotal d S xs+(rdWeightedCurrentExtrema d T ys).2)]
  · have Hmin: (rdWeightedCurrentExtrema d S xs).1-η*rdLength n≤
      min (rdWeightedCurrentExtrema d S xs).1
        (rdWeightedWordTotal d S xs+(rdWeightedCurrentExtrema d T ys).1):=by
        have hE:0≤η*rdLength n:=by linarith [abs_nonneg (rdWeightedCurrentExtrema d T ys).1,H.1]
        exact le_min (by linarith) (by linarith [Hx.1,Hlo.1])
    have Hmax:max (rdWeightedCurrentExtrema d S xs).2
        (rdWeightedWordTotal d S xs+(rdWeightedCurrentExtrema d T ys).2)≤
        (rdWeightedCurrentExtrema d S xs).2+η*rdLength n:=by
        have hE:0≤η*rdLength n:=by linarith [abs_nonneg (rdWeightedCurrentExtrema d T ys).2,H.2]
        exact max_le (by linarith) (by linarith [Hx.2,Hhi.2])
    linarith

theorem rd_weighted_span_fraction_append_bound {n:ℕ}(d η:ℝ)(hd:0<d)(hη:0<η)
    (S:Finset (Fin (n+1)))(xs ys:List (RDAttempt n)):
    |rdWeightedSpanFraction d S (occDensity d*rdLength n) (xs++ys)-
      rdWeightedSpanFraction d S (occDensity d*rdLength n) xs|≤
      2*η/occDensity d+(if rdCurrentWordHit d η ⟨rdNativeOccupationEnd S xs,0,0⟩ ys then 1 else 0):=by
  let K:=occDensity d*rdLength n
  have hρ:0<occDensity d:=by unfold occDensity;positivity
  have hK:0<K:=mul_pos hρ (rd_length_pos n)
  by_cases H:rdCurrentWordHit d η ⟨rdNativeOccupationEnd S xs,0,0⟩ ys
  · have h1:=rd_weighted_span_fraction_bounds d S K hK (xs++ys)
    have h2:=rd_weighted_span_fraction_bounds d S K hK xs
    simp only [H,if_true]
    change |rdWeightedSpanFraction d S K (xs++ys)-rdWeightedSpanFraction d S K xs|≤_
    rw [abs_le];constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,show 0≤2*η/occDensity d by positivity]
  · have HS:=rd_weighted_span_append_small_suffix d η S xs ys H
    simp only [H,if_false,add_zero]
    have hspan:|K-rdWeightedSpan d S (xs++ys)-(K-rdWeightedSpan d S xs)|≤2*η*rdLength n:=by
      rw [abs_le];constructor <;> linarith [HS.1,HS.2]
    have Hmax:=rd_max_zero_abs_le _ _ _ hspan
    change |max 0 (K-rdWeightedSpan d S (xs++ys))/K-max 0 (K-rdWeightedSpan d S xs)/K|≤_
    rw [←sub_div,abs_div,abs_of_pos hK,div_le_iff₀ hK]
    convert Hmax using 1
    dsimp [K];field_simp [hρ.ne']

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_weighted_extrema_append
#print axioms RubinsteinDuke.rd_native_nohit_weighted_extrema_bound
#print axioms RubinsteinDuke.rd_weighted_span_append_small_suffix
#print axioms RubinsteinDuke.rd_weighted_span_fraction_append_bound
