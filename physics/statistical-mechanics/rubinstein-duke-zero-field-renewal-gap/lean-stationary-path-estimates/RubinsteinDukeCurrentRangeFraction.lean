import RubinsteinDukeCurrentRange

open Finset
namespace RubinsteinDuke

noncomputable def rdCurrentRangeFraction {n:ℕ}(S:Finset (Fin (n+1)))(K:ℝ)(as:List (RDAttempt n)):ℝ:=
  max 0 (K-(((rdLeftCurrentExtrema S as).2:ℝ)-((rdLeftCurrentExtrema S as).1:ℝ)))/K

theorem rd_max_zero_abs_le (x y E:ℝ)(h:|x-y|≤E):|max 0 x-max 0 y|≤E:=by
  rw [abs_le] at h ⊢
  by_cases hx:0≤x <;> by_cases hy:0≤y
  · rw [max_eq_right hx,max_eq_right hy];exact h
  · rw [max_eq_right hx,max_eq_left (by linarith : y≤0)]
    constructor <;> linarith [h.1,h.2]
  · rw [max_eq_left (by linarith : x≤0),max_eq_right hy]
    constructor <;> linarith [h.1,h.2]
  · rw [max_eq_left (by linarith : x≤0),max_eq_left (by linarith : y≤0)]
    constructor <;> linarith [h.1,h.2]

theorem rd_int_toNat_real_max_zero (j:ℤ):(j.toNat:ℝ)=max 0 (j:ℝ):=by
  by_cases h:0≤j
  · rw [max_eq_right (by exact_mod_cast h)]
    exact_mod_cast Int.toNat_of_nonneg h
  · have hj:j≤0:=by omega
    rw [max_eq_left (by exact_mod_cast hj)]
    simp [Int.toNat_of_nonpos hj]

theorem rd_rank_window_count_le_initial {n:ℕ}(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    ((rdRankWindow S as).2+1-(rdRankWindow S as).1).toNat≤S.card:=by
  rw [←rd_rank_window_count]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem rd_rank_window_count_current_range {n:ℕ}(S:Finset (Fin (n+1)))(K E:ℝ)
    (as:List (RDAttempt n))(h:rdOccupationWordBand S K E as):
    |(((rdRankWindow S as).2+1-(rdRankWindow S as).1).toNat:ℝ)-
      max 0 (K-(((rdLeftCurrentExtrema S as).2:ℝ)-((rdLeftCurrentExtrema S as).1:ℝ)))|≤E:=by
  rw [rd_int_toNat_real_max_zero]
  apply rd_max_zero_abs_le
  rw [rd_rank_window_lower_current_min]
  push_cast
  have H:=rd_rank_window_upper_current_max S K E as h
  convert H using 2 <;> ring

theorem rd_current_range_fraction_bounds {n:ℕ}(S:Finset (Fin (n+1)))(K:ℝ)(hK:0<K)
    (as:List (RDAttempt n)):0≤rdCurrentRangeFraction S K as ∧ rdCurrentRangeFraction S K as≤1:=by
  unfold rdCurrentRangeFraction
  have H:=rd_left_current_extrema_order S as
  have hlo:((rdLeftCurrentExtrema S as).1:ℝ)≤0:=by exact_mod_cast H.1
  have hhi:0≤((rdLeftCurrentExtrema S as).2:ℝ):=by exact_mod_cast H.2
  constructor
  · exact div_nonneg (le_max_left _ _) hK.le
  · apply (div_le_iff₀ hK).mpr
    rw [one_mul,max_le_iff]
    constructor <;> linarith

/-- The true surviving uniform-rank fraction differs from the positive
part of one minus the normalized current span by at most 2E/K, if
all visited configurations have occupation within E of K>E. -/
theorem rd_actual_rank_fraction_current_range_error {n:ℕ}(S:Finset (Fin (n+1)))(K E:ℝ)
    (hK:0<K)(hE:E<K)(as:List (RDAttempt n))(h:rdOccupationWordBand S K E as):
    |rdRankWindowFraction S as-rdCurrentRangeFraction S K as|≤2*E/K:=by
  have hS:|(S.card:ℝ)-K|≤E:=by cases as <;> simp [rdOccupationWordBand] at h <;> tauto
  have hc:0<(S.card:ℝ):=by have H:=abs_le.mp hS; linarith [H.1]
  let c:ℝ:=(((rdRankWindow S as).2+1-(rdRankWindow S as).1).toNat:ℝ)
  let g:ℝ:=max 0 (K-(((rdLeftCurrentExtrema S as).2:ℝ)-((rdLeftCurrentExtrema S as).1:ℝ)))
  have hcg:|c-g|≤E:=rd_rank_window_count_current_range S K E as h
  have hc0:0≤c:=Nat.cast_nonneg _
  have hcc:c≤(S.card:ℝ):=by dsimp [c];exact_mod_cast rd_rank_window_count_le_initial S as
  have hd:|K-(S.card:ℝ)|≤E:=by rwa [abs_sub_comm]
  change |c/(S.card:ℝ)-g/K|≤2*E/K
  have HE:c/(S.card:ℝ)-g/K=(c/(S.card:ℝ))*(K-(S.card:ℝ))/K+(c-g)/K:=by
    field_simp [hc.ne',hK.ne'];ring
  rw [HE]
  calc
    _≤|(c/(S.card:ℝ))*(K-(S.card:ℝ))/K|+|(c-g)/K|:=abs_add_le _ _
    _≤E/K+E/K:=by
      rw [abs_div,abs_mul,abs_of_nonneg (div_nonneg hc0 hc.le),abs_of_pos hK,abs_div,abs_of_pos hK]
      have hq:c/(S.card:ℝ)≤1:=(div_le_one₀ hc).mpr hcc
      apply add_le_add _ (div_le_div_of_nonneg_right hcg hK.le)
      apply div_le_div_of_nonneg_right _ hK.le
      calc
        c/(S.card:ℝ)*|K-(S.card:ℝ)|≤1*|K-(S.card:ℝ)|:=mul_le_mul_of_nonneg_right hq (abs_nonneg _)
        _≤E:=by simpa using hd
    _=2*E/K:=by ring

#print axioms rd_rank_window_count_le_initial
#print axioms rd_rank_window_count_current_range
#print axioms rd_current_range_fraction_bounds
#print axioms rd_actual_rank_fraction_current_range_error
end RubinsteinDuke
