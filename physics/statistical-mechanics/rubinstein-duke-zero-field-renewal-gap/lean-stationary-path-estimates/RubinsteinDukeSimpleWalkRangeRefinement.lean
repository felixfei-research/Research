import RubinsteinDukeSimpleWalkBlockCover
open Filter
open scoped Topology
namespace RubinsteinDuke

noncomputable def rdWalkGridRangeMean (n:ℕ)(d T b:ℝ)(r:ℕ):ℝ:=
  let m:=rdWalkCount (rdWalkVariance d) (T/(r:ℝ)) n
  rdSignWordExpectation (r*m) (fun as=>rdGridPositivePartTest b (rdWalkGridIncrementList m (rdWalkDen n) as r))

noncomputable def rdWalkFullRangeMean (D b:ℝ)(k:ℕ):ℝ:=
  rdSignWordExpectation k (fun as=>rdGridPositivePartTest b (rdWalkFullIncrementList D as))

theorem rd_walk_grid_fraction_point_error (η D b:ℝ)(hη:0<η)(hb:0<b)(m r:ℕ)(as:List Bool)(hlen:as.length=r*m):
    |rdGridPositivePartTest b (rdWalkFullIncrementList D as)-rdGridPositivePartTest b (rdWalkGridIncrementList m D as r)|≤
      2*η/b+(if rdWalkBlockHit η D m as r then 1 else 0):=by
  by_cases h:rdWalkBlockHit η D m as r
  · rw [if_pos h,abs_le]
    have h1:=rd_grid_positive_part_range b hb (rdWalkFullIncrementList D as)
    have h2:=rd_grid_positive_part_range b hb (rdWalkGridIncrementList m D as r)
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,show 0≤2*η/b by positivity]
  · rw [if_neg h,add_zero]
    have H:=rd_walk_grid_good_span η D hη.le m r as hlen h
    unfold rdGridPositivePartTest
    rw [←sub_div,abs_div,abs_of_pos hb,div_le_div_iff_of_pos_right hb]
    apply rd_max_pair_error
    · simp [hη.le]
    · rw [show b-rdRealIncrementSpan (rdWalkFullIncrementList D as)-(b-rdRealIncrementSpan (rdWalkGridIncrementList m D as r))=
         -(rdRealIncrementSpan (rdWalkFullIncrementList D as)-rdRealIncrementSpan (rdWalkGridIncrementList m D as r)) by ring,abs_neg]
      exact H

theorem rd_walk_grid_fraction_expectation_error (η D b:ℝ)(hη:0<η)(hD:0<D)(hb:0<b)(m r:ℕ):
    |rdWalkFullRangeMean D b (r*m)-rdSignWordExpectation (r*m)
       (fun as=>rdGridPositivePartTest b (rdWalkGridIncrementList m D as r))|≤
      2*η/b+(r:ℝ)*(3*(m:ℝ)^2/(η^4*D^4)):=by
  let F:=fun as:List Bool=>rdGridPositivePartTest b (rdWalkFullIncrementList D as)
  let G:=fun as:List Bool=>rdGridPositivePartTest b (rdWalkGridIncrementList m D as r)
  let e:=fun as:List Bool=>2*η/b+(if rdWalkBlockHit η D m as r then 1 else 0)
  have H:=rd_sign_word_mono (r*m) F (fun as=>G as+e as) (fun as ha=>by
    have H:|F as-G as|≤e as:=rd_walk_grid_fraction_point_error η D b hη hb m r as ha
    linarith [(abs_le.mp H).2])
  have HH:=rd_sign_word_mono (r*m) G (fun as=>F as+e as) (fun as ha=>by
    have H:|F as-G as|≤e as:=rd_walk_grid_fraction_point_error η D b hη hb m r as ha
    linarith [(abs_le.mp H).1])
  simp only [e,rd_sign_word_add,rd_sign_word_constant] at H HH
  have HB:=rd_walk_block_union_bound η D hη hD m r
  change |rdSignWordExpectation (r*m) F-rdSignWordExpectation (r*m) G|≤_
  rw [abs_le]
  constructor <;> linarith

theorem rd_walk_grid_fraction_scaled_error (n:ℕ)(d T b η:ℝ)(hd:0≤d)(hT:0≤T)(hb:0<b)(hη:0<η)(r:ℕ)(hr:0<r):
    |rdWalkFullRangeMean (rdWalkDen n) b (r*rdWalkCount (rdWalkVariance d) (T/(r:ℝ)) n)-
      rdWalkGridRangeMean n d T b r|≤2*η/b+3*(rdWalkVariance d*T)^2/((r:ℝ)*η^4):=by
  let D:=rdWalkDen n
  let m:=rdWalkCount (rdWalkVariance d) (T/(r:ℝ)) n
  let a:=rdWalkVariance d*(T/(r:ℝ))
  have hD:0<D:=by unfold D rdWalkDen;positivity
  have hr':0<(r:ℝ):=by exact_mod_cast hr
  have ha:0≤a:=mul_nonneg (rd_walk_variance_nonnegative d hd) (div_nonneg hT (Nat.cast_nonneg _))
  have hm:(m:ℝ)≤a*D^2:=Nat.floor_le (mul_nonneg ha (sq_nonneg _))
  have hq:(m:ℝ)/D^2≤a:=(div_le_iff₀ (sq_pos_of_pos hD)).mpr hm
  have hq0:0≤(m:ℝ)/D^2:=by positivity
  have H:(m:ℝ)^2/D^4≤a^2:=by
    rw [show (m:ℝ)^2/D^4=((m:ℝ)/D^2)^2 by ring]
    exact pow_le_pow_left₀ hq0 hq 2
  have H1:=rd_walk_grid_fraction_expectation_error η D b hη hD hb m r
  refine H1.trans (add_le_add_left ?_ _)
  calc
    (r:ℝ)*(3*(m:ℝ)^2/(η^4*D^4))=(3*(r:ℝ)*((m:ℝ)^2/D^4))/η^4:=by ring
    _≤(3*(r:ℝ)*a^2)/η^4:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (by positivity)) (pow_nonneg hη.le _)
    _=3*(rdWalkVariance d*T)^2/((r:ℝ)*η^4):=by dsimp [a];field_simp

theorem rd_sign_word_expectation_ofReal (k:ℕ)(F:List Bool→ℝ):
    rdSignWordExpectation k (fun as=>(F as:ℂ))=(rdSignWordExpectation (A:=ℝ) k F:ℂ):=by
  induction k generalizing F with
  | zero=>rfl
  | succ k ih=>simp only [rdSignWordExpectation,ih,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat]

theorem rd_walk_grid_range_mean_limit_exists (d T b:ℝ)(hd:0≤d)(hT:0≤T)(hb:0<b)(r:ℕ)(hr:0<r):
    ∃ z:ℝ,Tendsto (fun n=>rdWalkGridRangeMean n d T b r) atTop (𝓝 z) ∧
      Tendsto (fun n=>rdStationaryGridTestExpectation n d T r (rdGridPositivePartTest b)) atTop (𝓝 z):=by
  let f:=rdGridPositivePartTest b
  obtain ⟨z,hz⟩:=rd_actual_grid_bounded_lipschitz_limit d T hd hT r hr f (2/b) (by positivity)
    (fun xs _=>rd_grid_positive_part_range b hb xs) (fun xs ys hx hy=>rd_grid_positive_part_lipschitz b hb xs ys (hx.trans hy.symm))
  have H:=rd_walk_grid_bounded_test_matches_actual d T hd hT r hr f (2/b) (by positivity)
    (fun xs _=>rd_grid_positive_part_range b hb xs) (fun xs ys hx hy=>rd_grid_positive_part_lipschitz b hb xs ys (hx.trans hy.symm)) z hz
  have H1:=Complex.continuous_re.continuousAt.tendsto.comp H
  have H2:=Complex.continuous_re.continuousAt.tendsto.comp hz
  refine ⟨z.re,H1.congr ?_,H2.congr ?_⟩
  · intro n
    change (rdWalkComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))).re=_
    unfold rdWalkComplexGridExpectation rdWalkGridRangeMean
    rw [rd_sign_word_expectation_ofReal,Complex.ofReal_re]
  · intro n
    change (rdComplexGridExpectation n d T r (fun xs=>(f xs:ℂ))).re=_
    unfold rdComplexGridExpectation rdStationaryGridTestExpectation
    rw [rd_complex_stationary_word_ofReal,Complex.ofReal_re]

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_walk_grid_fraction_scaled_error
#print axioms RubinsteinDuke.rd_walk_grid_range_mean_limit_exists
