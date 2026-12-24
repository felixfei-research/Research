import LJActualUniformEnthalpy

noncomputable section
open scoped BigOperators

namespace LJStacking

/-- Absolute late-lag cost with exactly the original (m-2) multiplicity, for m=n+4. -/
def tailPenalty (a γ : ℝ) (n : ℕ) : ℝ :=
  ((n+2 : ℕ) : ℝ) * |contrast a (((n+4 : ℕ) : ℝ)*γ)|

def coherentMargin (a γ : ℝ) : ℝ :=
  -contrast a (3*γ)/2 - ∑' n, tailPenalty a γ n

section Period
variable {N : ℕ} [NeZero N]

def layerGap (a γ : ℝ) (s : Registry N) (n : ℕ) : ℝ :=
  coherentLayer a γ (q s) n -
    ((1-f s)*coherentLayer a γ HCP n+f s*coherentLayer a γ FCC n)

theorem layerGap_eq (a γ : ℝ) (s : Registry N) (n : ℕ) :
    layerGap a γ s n = contrast a (((n+1 : ℕ) : ℝ)*γ) *
      (q s (n+1) - ((1-f s)*HCP (n+1) + f s*FCC (n+1))) := by
  unfold layerGap coherentLayer
  ring

theorem layerGap_summable (a γ : ℝ) (s : Registry N)
    (hS : Summable (coherentLayer a γ (q s))) (hH : Summable (coherentLayer a γ HCP))
    (hF : Summable (coherentLayer a γ FCC)) : Summable (layerGap a γ s) :=
  hS.sub ((hH.mul_left (1-f s)).add (hF.mul_left (f s)))

theorem coherentEnergy_gap_eq (pressure a γ : ℝ) (s : Registry N)
    (hS : Summable (coherentLayer a γ (q s))) (hH : Summable (coherentLayer a γ HCP))
    (hF : Summable (coherentLayer a γ FCC)) :
    coherentEnergy pressure a γ (q s) -
      ((1-f s)*coherentEnergy pressure a γ HCP + f s*coherentEnergy pressure a γ FCC) =
      ∑' n, layerGap a γ s n := by
  unfold layerGap coherentEnergy
  have hHH := hH.mul_left (1-f s)
  have hFF := hF.mul_left (f s)
  rw [hS.tsum_sub (hHH.add hFF), hHH.tsum_add hFF, tsum_mul_left, tsum_mul_left]
  ring

theorem layerGap_zero (a γ : ℝ) (s : Registry N) (hs : Admissible s) :
    layerGap a γ s 0 = 0 := by
  rw [layerGap_eq, q_one s hs]
  norm_num [HCP, FCC]

theorem layerGap_one (a γ : ℝ) (s : Registry N) (hs : Admissible s) :
    layerGap a γ s 1 = 0 := by
  rw [layerGap_eq, q_two s hs]
  norm_num [HCP, FCC]

theorem layerGap_two (a γ : ℝ) (s : Registry N) (hs : Admissible s) :
    layerGap a γ s 2 = (-contrast a (3*γ)/2) * (defectCount s / (N : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  rw [layerGap_eq, q_three s hs]
  norm_num [HCP, FCC] <;> field_simp [hN] <;> ring

theorem layerGap_tail_lower (a γ : ℝ) (s : Registry N) (hs : Admissible s) (n : ℕ) :
    -tailPenalty a γ n * (defectCount s / (N : ℝ)) ≤ layerGap a γ s (n+3) := by
  let J := contrast a (((n+4 : ℕ) : ℝ)*γ)
  let E := q s (n+4) - ((1-f s)*HCP (n+4)+f s*FCC (n+4))
  have hb : |E| ≤ ((n+2 : ℕ) : ℝ)*defectCount s/(N : ℝ) := q_lag_defect s hs (n+2)
  rw [layerGap_eq]
  change -tailPenalty a γ n * (defectCount s / (N : ℝ)) ≤ J * E
  calc
    _ = -(|J| * (((n+2 : ℕ) : ℝ)*defectCount s/(N : ℝ))) := by
      unfold tailPenalty
      dsimp only [J]
      ring
    _ ≤ -(|J| * |E|) := neg_le_neg (mul_le_mul_of_nonneg_left hb (abs_nonneg J))
    _ = -|J*E| := by rw [abs_mul]
    _ ≤ J*E := neg_abs_le _

/-- The actual infinite coherent energy inequality, including the exact m=3 gain,
the entire convergent upward-layer tail, and no common-registry assumption. -/
theorem coherent_chord_actual (pressure a γ : ℝ) (s : Registry N) (hs : Admissible s)
    (hS : Summable (coherentLayer a γ (q s))) (hH : Summable (coherentLayer a γ HCP))
    (hF : Summable (coherentLayer a γ FCC)) (hTail : Summable (tailPenalty a γ)) :
    (1-f s)*coherentEnergy pressure a γ HCP + f s*coherentEnergy pressure a γ FCC +
      coherentMargin a γ * (defectCount s/(N : ℝ)) ≤ coherentEnergy pressure a γ (q s) := by
  let E := layerGap a γ s
  let D := defectCount s/(N : ℝ)
  have hE : Summable E := layerGap_summable a γ s hS hH hF
  have hLate : Summable (fun n => E (n+3)) := (summable_nat_add_iff 3).2 hE
  have hLower : Summable (fun n => -tailPenalty a γ n * D) := hTail.neg.mul_right D
  have hT : (∑' n, -tailPenalty a γ n * D) ≤ ∑' n, E (n+3) :=
    Summable.tsum_le_tsum (layerGap_tail_lower a γ s hs) hLower hLate
  rw [tsum_mul_right, tsum_neg] at hT
  have hFirst : (∑ n ∈ Finset.range 3, E n) = (-contrast a (3*γ)/2)*D := by
    change (∑ n ∈ Finset.range 3, layerGap a γ s n) = _
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
      layerGap_zero a γ s hs, layerGap_one a γ s hs, layerGap_two a γ s hs] <;> rfl
  have hAll := Summable.sum_add_tsum_nat_add 3 hE
  rw [hFirst] at hAll
  have hGap : coherentEnergy pressure a γ (q s) -
      ((1-f s)*coherentEnergy pressure a γ HCP + f s*coherentEnergy pressure a γ FCC) = ∑' n, E n :=
    coherentEnergy_gap_eq pressure a γ s hS hH hF
  have hbd : coherentMargin a γ * D ≤ ∑' n, E n := calc
    _ = (-contrast a (3*γ)/2)*D + (-(∑' n, tailPenalty a γ n))*D := by
      unfold coherentMargin
      ring
    _ ≤ (-contrast a (3*γ)/2)*D + (∑' n, E (n+3)) := add_le_add_left hT _
    _ = _ := hAll
  change _ + coherentMargin a γ * D ≤ _
  linarith only [hGap, hbd]

/-- Strict non-pure lower comparison at the actual common uniform gap. The
positive numerical coefficient in the manuscript is an explicit input here,
not an asserted regenerated enclosure. -/
theorem original_uniform_mixed_chord_strict (pressure a γ : ℝ) (s : Registry N) (hs : Admissible s)
    (hmix : ∃ i j, flag s i ≠ flag s j)
    (hLiteral : ∀ i, Summable (upwardLiteral a γ s i))
    (hS : Summable (coherentLayer a γ (q s))) (hH : Summable (coherentLayer a γ HCP))
    (hF : Summable (coherentLayer a γ FCC)) (hTail : Summable (tailPenalty a γ))
    (hCert : (1585 : ℝ)/1000000000 < coherentMargin a γ) :
    min (coherentEnergy pressure a γ HCP) (coherentEnergy pressure a γ FCC) < uniformOriginalH pressure a γ s := by
  rw [uniformOriginalH_eq pressure a γ s hLiteral]
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hD := defectCount_pos_of_mixed s hmix
  have hcm : 0 < coherentMargin a γ := (by norm_num : (0 : ℝ) < 1585/1000000000).trans hCert
  have hPos := mul_pos hcm (div_pos hD hN)
  let H := coherentEnergy pressure a γ HCP
  let F := coherentEnergy pressure a γ FCC
  change min H F < _
  have hp : min H F ≤ (1-f s)*H+f s*F := calc
    min H F = (1-f s)*min H F + f s*min H F := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr (f_bounds s).2))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (f_bounds s).1)
  have hmain := coherent_chord_actual pressure a γ s hs hS hH hF hTail
  change (1-f s)*H + f s*F + coherentMargin a γ * (defectCount s/(N : ℝ)) ≤ _ at hmain
  exact hp.trans_lt ((lt_add_of_pos_right _ hPos).trans_le hmain)

end Period
end LJStacking

#print axioms LJStacking.equalLag_local_HCP
#print axioms LJStacking.equalLag_local_FCC
#print axioms LJStacking.q_two
#print axioms LJStacking.q_three
#print axioms LJStacking.q_lag_defect
#print axioms LJStacking.uniformOriginalH_eq
#print axioms LJStacking.coherent_chord_actual
#print axioms LJStacking.original_uniform_mixed_chord_strict
