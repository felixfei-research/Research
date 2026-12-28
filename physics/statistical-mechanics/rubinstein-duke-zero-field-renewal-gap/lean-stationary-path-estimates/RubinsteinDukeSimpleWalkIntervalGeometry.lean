import RubinsteinDukeSimpleWalkRangeRefinement
open Finset
namespace RubinsteinDuke

noncomputable def rdWalkRangeExtrema (D:ℝ)(as:List Bool):RDRangeExtrema:=
  ⟨(rdRealIncrementExtrema (rdWalkFullIncrementList D as)).1,
    (rdRealIncrementExtrema (rdWalkFullIncrementList D as)).2,
    by cases as <;> simp [rdRealIncrementExtrema,rdWalkFullIncrementList],
    by cases as <;> simp [rdRealIncrementExtrema,rdWalkFullIncrementList]⟩

theorem rd_walk_range_fraction_exact (D b:ℝ)(as:List Bool):
    rdRangeFraction b (rdWalkRangeExtrema D as)=rdGridPositivePartTest b (rdWalkFullIncrementList D as):=rfl

theorem rd_sign_survive_extrema (W:ℕ)(D:ℝ)(hD:0<D)(x:ℤ)(as:List Bool):
    rdSignSurvive W x as↔
      0<(x:ℝ)/D+(rdWalkRangeExtrema D as).lo ∧
      (x:ℝ)/D+(rdWalkRangeExtrema D as).hi<(W:ℝ)/D:=by
  induction as generalizing x with
  | nil=>
    simp only [rdSignSurvive,rdWalkRangeExtrema,rdWalkFullIncrementList,List.map_nil,rdRealIncrementExtrema,add_zero]
    constructor
    · intro h
      exact ⟨div_pos (by exact_mod_cast h.1) hD,div_lt_div_of_pos_right (by exact_mod_cast h.2) hD⟩
    · intro h
      constructor
      · have H:0<(x:ℝ):=by simpa using (lt_div_iff₀ hD).mp h.1
        exact_mod_cast H
      · exact_mod_cast (div_lt_div_iff_of_pos_right hD).mp h.2
  | cons a as ih=>
    simp only [rdSignSurvive,ih,rdWalkRangeExtrema,rdWalkFullIncrementList,List.map_cons,rdRealIncrementExtrema,
      Int.cast_add,add_div,add_min,add_max,add_zero,←add_assoc,lt_min_iff,max_lt_iff]
    have h0:0<x↔0<(x:ℝ)/D:=by
      constructor
      · intro h;exact div_pos (by exact_mod_cast h) hD
      · intro h;have H:0<(x:ℝ):=by simpa using (lt_div_iff₀ hD).mp h
        exact_mod_cast H
    have h1:x<(W:ℤ)↔(x:ℝ)/D<(W:ℝ)/D:=by
      rw [div_lt_div_iff_of_pos_right hD]
      exact_mod_cast (Iff.rfl : x<(W:ℤ)↔x<(W:ℤ))
    rw [h0,h1]
    tauto

theorem rd_walk_centered_lower_word (b w D:ℝ)(hb:0<b)(hw:0<w)(hwb:w<b)(hD:0<D)
    (j:ℕ)(hj:(2*(j:ℝ))/D≤w)(as:List Bool):
    (b-w)/b*(if rdSignSurvive (2*j) (j:ℤ) as then 1 else 0)≤
       rdGridPositivePartTest b (rdWalkFullIncrementList D as):=by
  by_cases h:rdSignSurvive (2*j) (j:ℤ) as
  · rw [if_pos h,mul_one,←rd_walk_range_fraction_exact]
    have H:=(rd_sign_survive_extrema (2*j) D hD (j:ℤ) as).mp h
    push_cast at H
    have Hspan:(rdWalkRangeExtrema D as).hi-(rdWalkRangeExtrema D as).lo≤w:=by
      linarith [H.1,H.2,hj]
    unfold rdRangeFraction
    apply div_le_div_of_nonneg_right _ hb.le
    linarith [le_max_right (0:ℝ) (b-((rdWalkRangeExtrema D as).hi-(rdWalkRangeExtrema D as).lo))]
  · rw [if_neg h,mul_zero]
    exact (rd_grid_positive_part_range b hb _).1

theorem rd_walk_centered_lower_mean (b w D:ℝ)(hb:0<b)(hw:0<w)(hwb:w<b)(hD:0<D)
    (j k:ℕ)(hj:(2*(j:ℝ))/D≤w):
    (b-w)/b*(Real.cos (Real.pi/((2*j:ℕ):ℝ)))^k*rdSignSine (2*j) (j:ℤ)≤rdWalkFullRangeMean D b k:=by
  by_cases hj0:0<j
  · have H:=rd_sign_word_mono k (fun as=>(b-w)/b*(if rdSignSurvive (2*j) (j:ℤ) as then (1:ℝ) else 0)) _ 
      (fun as _=>rd_walk_centered_lower_word b w D hb hw hwb hD j hj as)
    rw [rd_sign_word_smul] at H
    have HE:=rd_sign_killed_iter_word (2*j) k (fun _=>1) (j:ℤ)
    rw [←HE] at H
    have HL:=rd_sign_killed_survival_lower (2*j) (by omega) k (j:ℤ)
    have H2:=mul_le_mul_of_nonneg_left HL (div_nonneg (sub_nonneg.mpr hwb.le) hb.le)
    rw [←mul_assoc] at H2
    exact H2.trans H
  · have h0:j=0:=by omega
    subst j
    simp [rdSignSine]
    exact rd_sign_word_mono k (fun _=>0) _ (fun as _=>(rd_grid_positive_part_range b hb _).1) |> (by simpa [rd_sign_word_constant,rdWalkFullRangeMean] using ·)

/-- Rounded lattice intervals contain the finite real-grid covering
intervals strictly, with one lattice point of padding on each end. -/
theorem rd_walk_lattice_cover_survive (b s D:ℝ)(hb:0<b)(hs:0<s)(hD:0<D)(i:ℕ)(as:List Bool)
    (h:RDRangeInInterval (-((i:ℝ)*s)) (b+s) (rdWalkRangeExtrema D as)):
    rdSignSurvive (Nat.ceil ((b+s)*D)+3) ((Nat.ceil ((i:ℝ)*s*D)+1:ℕ):ℤ) as:=by
  apply (rd_sign_survive_extrema _ D hD _ _).mpr
  unfold RDRangeInInterval at h
  push_cast
  have H1:((i:ℝ)*s*D)≤(Nat.ceil ((i:ℝ)*s*D):ℝ):=Nat.le_ceil _
  have H2:(Nat.ceil ((i:ℝ)*s*D):ℝ)<(i:ℝ)*s*D+1:=Nat.ceil_lt_add_one (by positivity)
  have H3:(b+s)*D≤(Nat.ceil ((b+s)*D):ℝ):=Nat.le_ceil _
  constructor
  · have L: (-(i:ℝ)*s)<((Nat.ceil ((i:ℝ)*s*D):ℝ)+1)/D:=by
      apply (lt_div_iff₀ hD).mpr
      nlinarith [show 0≤(i:ℝ)*s*D by positivity]
    have Hpos: 0<((Nat.ceil ((i:ℝ)*s*D):ℝ)+1)/D+(-(i:ℝ)*s):=by
      have H: (i:ℝ)*s<((Nat.ceil ((i:ℝ)*s*D):ℝ)+1)/D:=(lt_div_iff₀ hD).mpr (by linarith)
      linarith
    linarith [h.1]
  · have H:( ((Nat.ceil ((i:ℝ)*s*D):ℝ)+1)/D + (-(i:ℝ)*s+(b+s)) )<
        ((Nat.ceil ((b+s)*D):ℝ)+3)/D:=by
      apply (lt_div_iff₀ hD).mpr
      rw [add_mul,div_mul_cancel₀ _ hD.ne']
      nlinarith only [H2,H3]
    linarith [h.2]

end RubinsteinDuke

#print axioms RubinsteinDuke.rd_sign_survive_extrema
#print axioms RubinsteinDuke.rd_walk_centered_lower_mean
#print axioms RubinsteinDuke.rd_walk_lattice_cover_survive
