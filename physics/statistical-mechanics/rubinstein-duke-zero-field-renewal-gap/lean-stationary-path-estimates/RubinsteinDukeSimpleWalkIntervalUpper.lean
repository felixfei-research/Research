import RubinsteinDukeSimpleWalkIntervalGeometry
open Finset
namespace RubinsteinDuke

theorem rd_sign_word_sum_expectation {ι:Type*}(S:Finset ι)(k:ℕ)(F:ι→List Bool→ℝ):
    rdSignWordExpectation k (fun as=>∑ i∈S,F i as)=∑ i∈S,rdSignWordExpectation k (F i):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [rd_sign_word_constant]
  | insert i S hi ih=>simp [Finset.sum_insert hi,rd_sign_word_add,ih]

theorem rd_walk_cover_interval_mean_upper (b s D:ℝ)(hb:0<b)(hs:0<s)(hD:0<D)(N k q:ℕ)
    (hN:b≤(N:ℝ)*s)(hq:0<q)
    (hW:2≤Nat.ceil ((b+s)*D)+3+2*q):
    rdWalkFullRangeMean D b k≤
      ((N:ℝ)+1)*(Real.cos (Real.pi/((Nat.ceil ((b+s)*D)+3+2*q:ℕ):ℝ)))^k/
        Real.sin (Real.pi*(q:ℝ)/((Nat.ceil ((b+s)*D)+3+2*q:ℕ):ℝ)):=by
  let W:=Nat.ceil ((b+s)*D)+3
  let lam:=Real.cos (Real.pi/((W+2*q:ℕ):ℝ))
  let α:=Real.sin (Real.pi*(q:ℝ)/((W+2*q:ℕ):ℝ))
  have hW':0<((W+2*q:ℕ):ℝ):=by exact_mod_cast (show 0<W+2*q by omega)
  have hq':0<(q:ℝ):=by exact_mod_cast hq
  have hangle:Real.pi*(q:ℝ)/((W+2*q:ℕ):ℝ)<Real.pi:=by
    apply (div_lt_iff₀ hW').mpr
    apply mul_lt_mul_of_pos_left _ Real.pi_pos
    exact_mod_cast (show q<W+2*q by omega)
  have hα:0<α:=Real.sin_pos_of_pos_of_lt_pi (by positivity) hangle
  have hlam:0≤lam:=by
    unfold lam
    have H:Real.pi/((W+2*q:ℕ):ℝ)≤Real.pi/2:=by
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      exact_mod_cast hW
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [show 0≤Real.pi/((W+2*q:ℕ):ℝ) by positivity,Real.pi_pos],H⟩
  let X:=fun i:ℕ=>((Nat.ceil ((i:ℝ)*s*D)+1:ℕ):ℤ)
  have Hpoint:∀ as:List Bool,
      rdGridPositivePartTest b (rdWalkFullIncrementList D as)≤
        ∑ i∈range (N+1),(if rdSignSurvive W (X i) as then (1:ℝ) else 0):=by
    intro as
    rw [←rd_walk_range_fraction_exact]
    refine (rd_range_fraction_interval_cover_upper b s hb hs N hN (rdWalkRangeExtrema D as)).trans ?_
    apply Finset.sum_le_sum
    intro i _
    unfold rdRangeIntervalIndicator
    by_cases h:RDRangeInInterval (-((i:ℝ)*s)) (b+s) (rdWalkRangeExtrema D as)
    · rw [if_pos h,if_pos (rd_walk_lattice_cover_survive b s D hb hs hD i as h)]
    · rw [if_neg h];split <;> norm_num
  have H:=rd_sign_word_mono k _ _ (fun as _=>Hpoint as)
  rw [rd_sign_word_sum_expectation] at H
  have Hi (i:ℕ):rdSignWordExpectation k (fun as=>if rdSignSurvive W (X i) as then (1:ℝ) else 0)≤lam^k/α:=by
    have HE:=rd_sign_killed_iter_word W k (fun _=>1) (X i)
    rw [←HE]
    apply (le_div_iff₀ hα).mpr
    have HH:=rd_sign_killed_survival_padded_upper W q k hq (X i)
    change α*_≤lam^k*_ at HH
    rw [mul_comm]
    exact HH.trans (mul_le_of_le_one_right (pow_nonneg hlam _) (rd_sign_sine_bounds _ (by omega) _).2)
  change rdWalkFullRangeMean D b k≤_
  refine H.trans ((Finset.sum_le_sum (fun i _=>Hi i)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  dsimp [lam,α,W];push_cast;ring

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_walk_cover_interval_mean_upper
