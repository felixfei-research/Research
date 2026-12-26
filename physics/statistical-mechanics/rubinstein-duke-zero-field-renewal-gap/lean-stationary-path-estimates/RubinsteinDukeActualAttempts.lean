import RubinsteinDukeRankStopping

open Finset
open scoped BigOperators
namespace RubinsteinDuke

abbrev RDAttempt (n : ℕ) := Fin n ⊕ Fin 4

def rdAttemptRate {n : ℕ} (d : ℝ) : RDAttempt n → ℝ
  | Sum.inl _ => 1
  | Sum.inr j => if j=0 ∨ j=2 then 2*d else 1

def rdAttemptNext {n : ℕ} (S : Finset (Fin (n+1))) : RDAttempt n → Finset (Fin (n+1))
  | Sum.inl i => S.map (Equiv.swap i.castSucc i.succ).toEmbedding
  | Sum.inr i => if i=0 then insert 0 S else if i=1 then S.erase 0 else
      if i=2 then insert (Fin.last n) S else S.erase (Fin.last n)

/-- Actual weighted current increment before dividing by total resistance. -/
noncomputable def rdAttemptRawIncrement {n : ℕ} (d : ℝ) (S : Finset (Fin (n+1))) :
    RDAttempt n → ℝ
  | Sum.inl i => indicatorAt S i.castSucc - indicatorAt S i.succ
  | Sum.inr i => if i=0 then (1-indicatorAt S 0)/(2*d+1) else
      if i=1 then -indicatorAt S 0/(2*d+1) else
      if i=2 then -(1-indicatorAt S (Fin.last n))/(2*d+1) else
        indicatorAt S (Fin.last n)/(2*d+1)

noncomputable def rdAttemptCurrentIncrement {n : ℕ} (d : ℝ) (S : Finset (Fin (n+1)))
    (a : RDAttempt n) : ℝ := rdAttemptRawIncrement d S a / ((n:ℝ)+2/(2*d+1))

theorem rdAttemptRate_nonneg {n : ℕ} (d : ℝ) (hd : 0 ≤ d) (a : RDAttempt n) :
    0 ≤ rdAttemptRate d a := by
  cases a with
  | inl i => simp [rdAttemptRate]
  | inr j => simp only [rdAttemptRate]; split_ifs <;> positivity

theorem rdAttemptRate_total (n : ℕ) (d : ℝ) :
    ∑ a : RDAttempt n, rdAttemptRate d a = (n:ℝ)+2*(2*d+1) := by
  rw [Fintype.sum_sum_type]
  simp [rdAttemptRate,Fin.sum_univ_succ]
  ring

/-- The rate generator of the actual attempt updates equals the original occupancy generator.
Inactive attempts simply contribute a zero increment to a test function. -/
theorem rdAttempt_generator_is_actual (n : ℕ) (d : ℝ) (S : Finset (Fin (n+1)))
    (F : Finset (Fin (n+1)) → ℝ) :
    (∑ a : RDAttempt n, rdAttemptRate d a * (F (rdAttemptNext S a) - F S)) =
      actualOccupancyGenerator n d F S := by
  rw [Fintype.sum_sum_type]
  simp only [rdAttemptRate,rdAttemptNext,one_mul,actualOccupancyGenerator,occEdge]
  have h0 : 2*d*(F (insert 0 S)-F S)+(F (S.erase 0)-F S) = occEnd d 0 F S := by
    by_cases h : (0:Fin (n+1))∈S
    · simp [occEnd,h,Finset.insert_eq_of_mem h]
    · simp [occEnd,h]
  have h1 : 2*d*(F (insert (Fin.last n) S)-F S)+(F (S.erase (Fin.last n))-F S) =
      occEnd d (Fin.last n) F S := by
    by_cases h : Fin.last n∈S
    · simp [occEnd,h,Finset.insert_eq_of_mem h]
    · simp [occEnd,h]
  simp [Fin.sum_univ_succ]
  linarith only [h0,h1]

theorem rd_bulk_current_telescope (n : ℕ) (F : Fin (n+1) → ℝ) :
    (∑ i : Fin n, (F i.castSucc-F i.succ)) = F 0-F (Fin.last n) := by
  rw [Finset.sum_sub_distrib]
  have h0 := Fin.sum_univ_succ F
  have h1 := Fin.sum_univ_castSucc F
  linarith

/-- Exact first moment of the actual jump increments under all attempt clocks. -/
theorem rdAttempt_raw_drift_zero (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (S : Finset (Fin (n+1))) :
    ∑ a : RDAttempt n, rdAttemptRate d a * rdAttemptRawIncrement d S a = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [rdAttemptRate,rdAttemptRawIncrement,one_mul]
  rw [rd_bulk_current_telescope]
  simp [Fin.sum_univ_succ]
  have hk : 2*d+1 ≠ 0 := by positivity
  field_simp
  ring

theorem rdAttempt_current_drift_zero (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (S : Finset (Fin (n+1))) :
    ∑ a : RDAttempt n, rdAttemptRate d a * rdAttemptCurrentIncrement d S a = 0 := by
  simp only [rdAttemptCurrentIncrement,← mul_div_assoc]
  rw [← Finset.sum_div,rdAttempt_raw_drift_zero n d hd S,zero_div]

theorem rd_bulk_increment_square (n : ℕ) (i : Fin n) (S : Finset (Fin (n+1))) :
    (indicatorAt S i.castSucc-indicatorAt S i.succ)^2 =
      if activeEdge i.castSucc i.succ S then 1 else 0 := by
  by_cases h : i.castSucc∈S <;> by_cases h' : i.succ∈S <;>
    norm_num [indicatorAt,activeEdge,h,h']

theorem rd_boundary_raw_square (d : ℝ) {n : ℕ} (i : Fin (n+1)) (S : Finset (Fin (n+1))) :
    2*d*((1-indicatorAt S i)/(2*d+1))^2+(-indicatorAt S i/(2*d+1))^2 =
      (if i∈S then 1 else 2*d)/(2*d+1)^2 := by
  by_cases h : i∈S <;> simp [indicatorAt,h,div_eq_mul_inv]

/-- Exact jump-square rate for the actual native attempt increments, at every configuration. -/
theorem rdAttempt_current_square_rate (n : ℕ) (d : ℝ) (S : Finset (Fin (n+1))) :
    ∑ a : RDAttempt n, rdAttemptRate d a * (rdAttemptCurrentIncrement d S a)^2 =
      rdBracketDensity n d S := by
  simp only [rdAttemptCurrentIncrement,div_pow,← mul_div_assoc]
  rw [← Finset.sum_div,Fintype.sum_sum_type]
  simp only [rdAttemptRate,rdAttemptRawIncrement,one_mul,rd_bulk_increment_square]
  simp [Fin.sum_univ_succ]
  have h0 := rd_boundary_raw_square d (0:Fin (n+1)) S
  have h1 := rd_boundary_raw_square d (Fin.last n) S
  have hneg (i : Fin (n+1)) : ((indicatorAt S i-1)/(2*d+1))^2 =
      ((1-indicatorAt S i)/(2*d+1))^2 := by rw [← neg_sub,neg_div,neg_sq]
  have hneg' (i : Fin (n+1)) : (indicatorAt S i/(2*d+1))^2 =
      (-indicatorAt S i/(2*d+1))^2 := by rw [neg_div,neg_sq]
  rw [hneg (Fin.last n),hneg' (Fin.last n)]
  unfold rdBracketDensity
  simp only [Finset.sum_boole]
  congr 1
  linarith only [h0,h1]

end RubinsteinDuke

#print axioms RubinsteinDuke.rdAttemptRate_total
#print axioms RubinsteinDuke.rdAttempt_generator_is_actual
#print axioms RubinsteinDuke.rdAttempt_current_drift_zero
#print axioms RubinsteinDuke.rdAttempt_current_square_rate
