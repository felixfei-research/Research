import GibbsProfile
open scoped BigOperators
open Filter Set
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "A" => Block k → ℝ
theorem cyclicEnergy_sub (n : ℕ) (f g : A) (u : Fin (n+k+1)→Bool) :
    cyclicEnergy (f-g) u = cyclicEnergy f u-cyclicEnergy g u := by
  simp [cyclicEnergy,Pi.sub_apply,Finset.sum_sub_distrib]

theorem rare_penalty_flip_abs (n : ℕ) (i : Fin (n+k+1)) (u : Fin (n+k+1)→Bool) :
    |cyclicEnergy (wholeWordPenalty (k:=k)) (flip i u)-cyclicEnergy wholeWordPenalty u| ≤ 2 := by
  calc
    _ = |(blockInteraction wholeWordPenalty).circle (flip i u)-
        (blockInteraction wholeWordPenalty).circle u| := by simp only [blockInteraction_circle]
    _ ≤ 2*(blockInteraction (wholeWordPenalty (k:=k))).normB :=
      (blockInteraction wholeWordPenalty).circle_flip u i
    _ ≤ 2 := by linarith [blockInteraction_rare_norm_le (k:=k)]

theorem local_strip_flip_from_stage_quotient (base p : A) (t M C : ℝ)
    (ht : |t| ≤ 8*M)
    (hQ : quotientNorm (blockInteraction (p+t • wholeWordPenalty-base)) ≤ 2*M)
    (hbase : ∀ n (i : Fin (n+k+1)) (u : Fin (n+k+1)→Bool),
      cyclicEnergy base (flip i u)-cyclicEnergy base u ≤ C)
    (n : ℕ) (i : Fin (n+k+1)) (u : Fin (n+k+1)→Bool) :
    cyclicEnergy p (flip i u)-cyclicEnergy p u ≤ C+20*M := by
  have hb := hbase n i u
  have hd := quotient_cyclic_local_flip (p+t • wholeWordPenalty-base) n u i
  have hd' : |cyclicEnergy (p+t • wholeWordPenalty-base) (flip i u) -
    cyclicEnergy (p+t • wholeWordPenalty-base) u| ≤ 4*M := by linarith
  have hY := rare_penalty_flip_abs n i u
  have htY : |t * (cyclicEnergy (wholeWordPenalty (k:=k)) (flip i u) -
      cyclicEnergy wholeWordPenalty u)| ≤ 16*M := by
    rw [abs_mul]
    linarith [mul_le_mul (ht) hY (abs_nonneg _) (show 0≤8*M by linarith [abs_nonneg t])]
  have hlast := (abs_le.mp hd').2
  rw [cyclicEnergy_sub,cyclicEnergy_sub,cyclic_energy_add_penalty,cyclic_energy_add_penalty] at hlast
  linarith [(abs_le.mp htY).1, (abs_le.mp htY).2]

theorem exact_one_stage_strict_pressure_exclusion_fixed_size (rflow : A)
    (hflow : Flow (@src k) (@dst k) rflow)
    (W Aminus : A) (r : Fin (k+1)) (θ a M C γ : ℝ)
    (hr : 2*(r.val:ℤ)+1 < ((k+1:ℕ):ℤ))
    (hW : ShortBlock r.val W) (hA : ShortBlock r.val Aminus)
    (ha : 0<a) (hM : 0<M)
    (hQ : quotientNorm (blockInteraction (stageResidual W Aminus r θ a M)) ≤ 2*M)
    (hbase : ∀ n (i : Fin (n+k+1)) (u : Fin (n+k+1)→Bool),
      cyclicEnergy (Aminus+a • bond r) (flip i u)-cyclicEnergy (Aminus+a • bond r) u ≤ C)
    (hRare : mean rflow wholeWordPenalty ≤
      (logistic (C+20*M))^(k+1)/((k+1:ℕ):ℝ))
    (hgap : |θ| ≤ a/2 → exactBinaryObjective rflow hflow (Aminus+a • bond r)+γ ≤
      exactBinaryObjective rflow hflow (W+θ • bond r))
    (hsize : 24*M*((logistic (C+20*M))^(k+1)/((k+1:ℕ):ℝ)) < γ) :
    exactBinaryObjective rflow hflow ((Aminus+a • bond r)+(16*M) • wholeWordPenalty) <
      exactBinaryObjective rflow hflow (W+θ • (bond r+(16*M/a) • wholeWordPenalty)) := by
  let p := W+θ • bond r
  let base := Aminus+a • bond r
  let t := 16*M*θ/a
  let b := (logistic (C+20*M))^(k+1)/((k+1:ℕ):ℝ)
  obtain ⟨ht,hth⟩ := exact_stage_coeff_bound W Aminus r θ a M hr hW hA ha hM hQ
  have hp : W+θ • (bond r+(16*M/a) • wholeWordPenalty) = p+t • wholeWordPenalty := by
    funext e
    dsimp [p,t]; ring
  have hQr : quotientNorm (blockInteraction (p+t • wholeWordPenalty-base)) ≤ 2*M := by
    unfold stageResidual at hQ
    rw [hp] at hQ
    exact hQ
  have hb : 0≤b := by dsimp [b]; exact div_nonneg (pow_nonneg (logistic_pos _).le _) (by positivity)
  have hR₀ : 0 ≤ mean rflow wholeWordPenalty := by
    unfold mean
    apply Finset.sum_nonneg
    intro e _
    apply mul_nonneg (hflow.1 e)
    unfold wholeWordPenalty
    split <;> positivity
  have hJ := periodic_pressure_rareWord_lower rflow hflow p t (C+20*M)
    (fun n i u _ => local_strip_flip_from_stage_quotient base p t M C ht hQr hbase n i u)
  change exactBinaryObjective rflow hflow p + t*mean rflow wholeWordPenalty - max t 0*b ≤ _ at hJ
  have hupper := periodic_pressure_nonnegative_word_upper rflow hflow base (16*M)
    (by positivity)
  have hR : mean rflow wholeWordPenalty ≤ b := hRare
  have hlow : -(8*M)*b ≤ t*mean rflow wholeWordPenalty - max t 0*b := by
    by_cases hh : 0≤t
    · rw [max_eq_left hh]
      have he : t*mean rflow wholeWordPenalty-t*b = -(t*(b-mean rflow wholeWordPenalty)) := by ring
      rw [he,neg_mul,neg_le_neg_iff]
      have ht' : t ≤ 8*M := (le_abs_self t).trans ht
      have hb' : b-mean rflow wholeWordPenalty ≤ b := by linarith
      exact mul_le_mul ht' hb' (by linarith) (by positivity)
    · rw [max_eq_right (le_of_not_ge hh),zero_mul,sub_zero]
      have ht' : -(8*M)≤t := (abs_le.mp ht).1
      calc
        _ ≤ -(8*M)*mean rflow wholeWordPenalty := mul_le_mul_of_nonpos_left hR (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right ht' hR₀
  have hR' := mul_le_mul_of_nonneg_left hR (show 0 ≤ 16*M by positivity)
  rw [hp]
  have hh := hgap hth
  change _ < exactBinaryObjective rflow hflow (p+t • wholeWordPenalty)
  change 24*M*b < γ at hsize
  nlinarith
#print axioms exact_one_stage_strict_pressure_exclusion_fixed_size
end GibbsFit.Binary
