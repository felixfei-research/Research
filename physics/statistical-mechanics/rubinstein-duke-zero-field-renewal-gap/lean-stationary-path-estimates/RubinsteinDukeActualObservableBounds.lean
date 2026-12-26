import RubinsteinDukeBoundedDifference

open Finset
open scoped BigOperators
namespace RubinsteinDuke

def rdParticleNumber {n : ℕ} (S : Finset (Fin (n+1))) : ℝ := S.card

theorem rdParticleNumber_bounded_difference (n : ℕ) (i : Fin (n+1)) (S : Finset (Fin (n+1))) :
    |rdParticleNumber (insert i S)-rdParticleNumber S| ≤ 1 := by
  by_cases h : i∈S
  · simp [Finset.insert_eq_of_mem h]
  · simp [rdParticleNumber,Finset.card_insert_of_notMem h]

theorem rdParticleNumber_mean (n : ℕ) (ρ : ℝ) :
    rdExpectation ρ (rdParticleNumber (n:=n)) = ρ*((n:ℝ)+1) := by
  have h (S : Finset (Fin (n+1))) :
      rdParticleNumber S = ∑ i : Fin (n+1), indicatorAt S i := by
    simp [rdParticleNumber,indicatorAt]
  have hh : (rdParticleNumber (n:=n)) = ∑ i : Fin (n+1), (fun S => indicatorAt S i) := by
    funext S
    rw [Finset.sum_apply,h]
  rw [hh,map_sum]
  simp_rw [rdExpectation_indicator]
  simp
  ring

theorem rdTailResistance_bounds (L : ℕ) (κ : ℝ) (hκ : 0 < κ) (j : ℕ) :
    0 ≤ rdTailResistance L κ j ∧ rdTailResistance L κ j ≤ rdTotalResistance L κ := by
  unfold rdTailResistance rdTotalResistance
  have hpos (i : ℕ) : 0 ≤ rdResistance L κ i := by unfold rdResistance; split_ifs <;> positivity
  constructor
  · exact Finset.sum_nonneg (fun i _ => by split_ifs; exact hpos i; norm_num)
  · exact Finset.sum_le_sum (fun i _ => by split_ifs <;> simp [hpos])

noncomputable def rdActualHeight (n : ℕ) (d : ℝ) (S : Finset (Fin (n+1))) : ℝ :=
  ∑ i ∈ S, rdTailResistance (n+1) (2*d+1) i.val / rdTotalResistance (n+1) (2*d+1)

theorem rdActualHeight_bounded_difference (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (i : Fin (n+1)) (S : Finset (Fin (n+1))) :
    |rdActualHeight n d (insert i S)-rdActualHeight n d S| ≤ 1 := by
  by_cases h : i∈S
  · simp [Finset.insert_eq_of_mem h]
  · have hk : 0 < 2*d+1 := by positivity
    have hR := rdTotalResistance_positive (n+1) (by omega) (2*d+1) hk
    have hb := rdTailResistance_bounds (n+1) (2*d+1) hk i.val
    unfold rdActualHeight
    rw [Finset.sum_insert h,add_sub_cancel_right,abs_of_nonneg (div_nonneg hb.1 hR.le)]
    exact (div_le_iff₀ hR).mpr (by simpa using hb.2)

theorem rdActualHeight_matches_current_height (n : ℕ) (d : ℝ) (S : Finset (Fin (n+1))) :
    rdActualHeight n d S =
      rdHeight (n+1) (2*d+1) (fun j => if h:j<n+1 then indicatorAt S ⟨j,h⟩ else 0) := by
  unfold rdHeight rdActualHeight
  rw [← Finset.sum_div]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Fin.isLt,dite_true,indicatorAt,mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

noncomputable def rdBulkActivity {n : ℕ} (S : Finset (Fin (n+1))) (i : Fin n) : ℝ :=
  if activeEdge i.castSucc i.succ S then 1 else 0

noncomputable def rdEndActivity {n : ℕ} (d : ℝ) (S : Finset (Fin (n+1))) (i : Fin (n+1)) : ℝ :=
  (if i∈S then 1 else 2*d)/(2*d+1)^2

theorem rdEndActivity_bounded_difference (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (i j : Fin (n+1)) (S : Finset (Fin (n+1))) :
    |rdEndActivity d (insert i S) j-rdEndActivity d S j| ≤ 1 := by
  by_cases hi : j=i
  · subst j
    by_cases hS : i∈S
    · simp [Finset.insert_eq_of_mem hS]
    · have hk : 0 < 2*d+1 := by positivity
      have h : |1-2*d| ≤ 2*d+1 := abs_le.mpr ⟨by linarith,by linarith⟩
      unfold rdEndActivity
      simp only [Finset.mem_insert_self,if_true,hS,if_false]
      rw [← sub_div,abs_div,abs_of_pos (sq_pos_of_pos hk)]
      exact (div_le_iff₀ (sq_pos_of_pos hk)).mpr (h.trans (by nlinarith))
  · by_cases hS : j∈S <;> simp [rdEndActivity,Finset.mem_insert,hi,hS]

theorem rdBulkActivity_insert_local (n : ℕ) (j : Fin (n+1)) (S : Finset (Fin (n+1))) (i : Fin n) :
    |rdBulkActivity (insert j S) i-rdBulkActivity S i| ≤
      (if i.castSucc=j then (1:ℝ) else 0)+(if i.succ=j then 1 else 0) := by
  have hbound : |rdBulkActivity (insert j S) i-rdBulkActivity S i| ≤ 1 := by
    unfold rdBulkActivity
    split_ifs <;> norm_num
  by_cases h0 : i.castSucc=j
  · by_cases h1 : i.succ=j <;> simp [h0,h1] <;> linarith
  · by_cases h1 : i.succ=j
    · simpa [h0,h1] using hbound
    · simp [h0,h1,rdBulkActivity,activeEdge,Finset.mem_insert]

theorem rdBulkActivity_total_bounded_difference (n : ℕ) (j : Fin (n+1)) (S : Finset (Fin (n+1))) :
    |(∑ i : Fin n,rdBulkActivity (insert j S) i)-(∑ i : Fin n,rdBulkActivity S i)| ≤ 2 := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => rdBulkActivity_insert_local n j S i)).trans ?_
  rw [Finset.sum_add_distrib]
  have h0 : (∑ i : Fin n, if i.castSucc=j then (1:ℝ) else 0) ≤ 1 := by
    by_cases h : ∃ i : Fin n, i.castSucc=j
    · obtain ⟨i,hi⟩ := h
      rw [Finset.sum_eq_single i,if_pos hi]
      · intro x _ hx
        have hn : x.castSucc≠j := by
          intro hh; apply hx
          have hval := congrArg (fun v : Fin (n+1) => v.val) (hh.trans hi.symm)
          exact Fin.ext hval
        simp [hn]
      · simp
    · push_neg at h
      simp [h]
  have h1 : (∑ i : Fin n, if i.succ=j then (1:ℝ) else 0) ≤ 1 := by
    by_cases h : ∃ i : Fin n, i.succ=j
    · obtain ⟨i,hi⟩ := h
      rw [Finset.sum_eq_single i,if_pos hi]
      · intro x _ hx
        have hn : x.succ≠j := by
          intro hh; apply hx; apply Fin.ext
          have hval := congrArg Fin.val (hh.trans hi.symm)
          change x.val+1=i.val+1 at hval
          omega
        simp [hn]
      · simp
    · push_neg at h
      simp [h]
  linarith

/-- Numerator of the actual weighted current jump-square density; it is a sum of the
actual two reservoir activities and the actual nearest-neighbour activities. -/
noncomputable def rdRawBracket (n : ℕ) (d : ℝ) (S : Finset (Fin (n+1))) : ℝ :=
  rdEndActivity d S 0 + (∑ i : Fin n,rdBulkActivity S i) + rdEndActivity d S (Fin.last n)

theorem rdRawBracket_bounded_difference (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (j : Fin (n+1)) (S : Finset (Fin (n+1))) :
    |rdRawBracket n d (insert j S)-rdRawBracket n d S| ≤ 4 := by
  unfold rdRawBracket
  rw [show rdEndActivity d (insert j S) 0 + (∑ i : Fin n,rdBulkActivity (insert j S) i) +
      rdEndActivity d (insert j S) (Fin.last n) -
      (rdEndActivity d S 0+(∑ i : Fin n,rdBulkActivity S i)+rdEndActivity d S (Fin.last n)) =
        (rdEndActivity d (insert j S) 0-rdEndActivity d S 0) +
        ((∑ i : Fin n,rdBulkActivity (insert j S) i)-(∑ i : Fin n,rdBulkActivity S i)) +
        (rdEndActivity d (insert j S) (Fin.last n)-rdEndActivity d S (Fin.last n)) by ring]
  calc
    _ ≤ |(rdEndActivity d (insert j S) 0-rdEndActivity d S 0) +
        ((∑ i : Fin n,rdBulkActivity (insert j S) i)-(∑ i : Fin n,rdBulkActivity S i))| +
        |rdEndActivity d (insert j S) (Fin.last n)-rdEndActivity d S (Fin.last n)| := abs_add_le _ _
    _ ≤ (|rdEndActivity d (insert j S) 0-rdEndActivity d S 0|+
          |(∑ i : Fin n,rdBulkActivity (insert j S) i)-(∑ i : Fin n,rdBulkActivity S i)|) +
          |rdEndActivity d (insert j S) (Fin.last n)-rdEndActivity d S (Fin.last n)| :=
        add_le_add_right (abs_add_le _ _) _
    _ ≤ _ := by
      linarith [rdEndActivity_bounded_difference n d hd j 0 S,
        rdBulkActivity_total_bounded_difference n j S,
        rdEndActivity_bounded_difference n d hd j (Fin.last n) S]

theorem rdRawBracket_matches (n : ℕ) (d : ℝ) (S : Finset (Fin (n+1))) :
    rdBracketDensity n d S = rdRawBracket n d S / ((n:ℝ)+2/(2*d+1))^2 := rfl

theorem rdRawBracket_mean (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    rdExpectation (occDensity d) (rdRawBracket n d) =
      2*occDensity d*(1-occDensity d)*((n:ℝ)+2/(2*d+1)) := by
  let R := (n:ℝ)+2/(2*d+1)
  have hR : 0 < R := by unfold R; positivity
  have he : rdBracketDensity n d = (1/R^2) • rdRawBracket n d := by
    funext S
    rw [rdRawBracket_matches]
    simp [R,div_eq_mul_inv,mul_comm]
  have hh := rd_actual_bracket_mean n d hd
  rw [he,map_smul,smul_eq_mul] at hh
  change (1/R^2)*(rdExpectation (occDensity d) (rdRawBracket n d)) =
    2*occDensity d*(1-occDensity d)/R at hh
  field_simp at hh
  have hR2 : R ≠ 0 := hR.ne'
  apply (mul_right_cancel₀ hR2)
  nlinarith [hh]

end RubinsteinDuke

#print axioms RubinsteinDuke.rdParticleNumber_mean
#print axioms RubinsteinDuke.rdActualHeight_bounded_difference
#print axioms RubinsteinDuke.rdActualHeight_matches_current_height
#print axioms RubinsteinDuke.rdRawBracket_bounded_difference
#print axioms RubinsteinDuke.rdRawBracket_mean
