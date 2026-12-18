import FA1FFrontInteriorDissipation
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace FA1FFront

def flowEntropy (a b : ℝ) : ℝ := (a-b)*Real.log (a/b)

private lemma flow_log_bound {a b t : ℝ} (ha : 0<a) (hb : 0<b) (ht : 0<t) :
    a-b*t ≤ a*(Real.log (a/b) - Real.log t) := by
  have H := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos
    (div_pos (div_pos ha hb) ht)) ha.le
  rw [Real.log_div (div_ne_zero ha.ne' hb.ne') ht.ne'] at H
  convert H using 1
  field_simp

lemma flowEntropy_nonneg {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0 ≤ flowEntropy a b := by
  have H := flow_log_bound ha hb zero_lt_one
  have H' := flow_log_bound hb ha zero_lt_one
  rw [Real.log_div ha.ne' hb.ne'] at H
  rw [Real.log_div hb.ne' ha.ne'] at H'
  simp only [Real.log_one,sub_zero,mul_one] at H H'
  unfold flowEntropy
  rw [Real.log_div ha.ne' hb.ne']
  linarith only [H,H']

private lemma entropy_merge_one {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0<a₀) (ha₁ : 0<a₁) (hb₀ : 0<b₀) (hb₁ : 0<b₁) :
    (a₀+a₁)*Real.log ((a₀+a₁)/(b₀+b₁)) ≤ a₀*Real.log (a₀/b₀) + a₁*Real.log (a₁/b₁) := by
  let t := (a₀+a₁)/(b₀+b₁)
  have ht : 0<t := div_pos (add_pos ha₀ ha₁) (add_pos hb₀ hb₁)
  have E : (b₀+b₁)*t=a₀+a₁ := by
    dsimp [t]
    field_simp
  have F : a₀-b₀*t+(a₁-b₁*t)=0 := by nlinarith only [E]
  have H := add_le_add (flow_log_bound ha₀ hb₀ ht) (flow_log_bound ha₁ hb₁ ht)
  rw [F] at H
  change (a₀+a₁)*Real.log t ≤ _
  nlinarith only [H]

lemma flowEntropy_merge {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0<a₀) (ha₁ : 0<a₁) (hb₀ : 0<b₀) (hb₁ : 0<b₁) :
    flowEntropy (a₀+a₁) (b₀+b₁) ≤ flowEntropy a₀ b₀ + flowEntropy a₁ b₁ := by
  have H := entropy_merge_one ha₀ ha₁ hb₀ hb₁
  have H' := entropy_merge_one hb₀ hb₁ ha₀ ha₁
  rw [Real.log_div (add_pos ha₀ ha₁).ne' (add_pos hb₀ hb₁).ne',
    Real.log_div ha₀.ne' hb₀.ne',Real.log_div ha₁.ne' hb₁.ne'] at H
  rw [Real.log_div (add_pos hb₀ hb₁).ne' (add_pos ha₀ ha₁).ne',
    Real.log_div hb₀.ne' ha₀.ne',Real.log_div hb₁.ne' ha₁.ne'] at H'
  unfold flowEntropy
  rw [Real.log_div (add_pos ha₀ ha₁).ne' (add_pos hb₀ hb₁).ne',
    Real.log_div ha₀.ne' hb₀.ne',Real.log_div ha₁.ne' hb₁.ne']
  linarith only [H,H']

theorem actualBulkEntropy_nonneg (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    0≤actualBulkEntropy m q ρ := by
  unfold actualBulkEntropy
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_nonneg
  intro i hi
  let j : Fin (m+1) := ⟨i,(Finset.mem_range.mp hi).trans (Nat.lt_succ_self _)⟩
  change 0 ≤ -(∫ x,localEntropy (m+1) j.val q ρ x ∂ρ)
  rw [trueInteriorDissipation_exact j (Finset.mem_range.mp hi) hq hQ ρ hρ]
  unfold trueInteriorDissipation
  apply Finset.sum_nonneg
  intro u _
  split
  · exact flowEntropy_nonneg
      (mul_pos hq (prefixLaw_pos _ hq hQ ρ hρ _))
      (mul_pos (sub_pos.mpr hQ) (prefixLaw_pos _ hq hQ ρ hρ _))
  · exact le_rfl

#print axioms actualBulkEntropy_nonneg
lemma setBit_castSucc_extend {m : ℕ} (i : Fin (m+1)) (b r : Bool) (u : FiniteState m) :
    setBit i.castSucc b (Fin.snoc u r) = Fin.snoc (setBit i b u) r := by
  funext v
  refine Fin.succAboveCases i.castSucc ?_ (fun k => ?_) v
  · rw [setBit_apply_same,Fin.snoc_castSucc,setBit_apply_same]
  · rw [setBit_apply_succAbove]
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [Fin.snoc_last,Fin.succAbove_castSucc_of_le _ _ i.le_last]
      have E : (Fin.last m).succ = Fin.last (m+1) := rfl
      rw [E,Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      have E : i.castSucc.succAbove j.castSucc=(i.succAbove j).castSucc := by
        by_cases D : j.castSucc < i
        · rw [Fin.succAbove_castSucc_of_lt _ _ D,Fin.succAbove_of_castSucc_lt _ _ D]
        · have D' : i ≤ j.castSucc := le_of_not_gt D
          rw [Fin.succAbove_castSucc_of_le _ _ D',Fin.succAbove_of_le_castSucc _ _ D']; rfl
      rw [E,Fin.snoc_castSucc,setBit_apply_succAbove]

lemma insideLegal_extend {m : ℕ} (i : Fin (m+1)) (hi : i.val<m)
    (u : FiniteState m) (r : Bool) :
    insideLegal i.castSucc (Fin.snoc u r)=insideLegal i u := by
  unfold insideLegal
  rw [setBit_castSucc_extend]
  have E (j : ℕ) (hj : j < m+1) :
      extendState (m+2) (Fin.snoc (setBit i false u) r) j =
        extendState (m+1) (setBit i false u) j := by
    have hj' : j < m+2 := by omega
    unfold extendState
    rw [dif_pos hj',dif_pos hj]
    exact Fin.snoc_castSucc _ _ ⟨j,hj⟩
  change legal _ i.val = _
  unfold legal
  rw [E _ (by omega : i.val-1<m+1), E _ (by omega : i.val+1<m+1)]

theorem actualInterior_dissipation_monotone {m : ℕ} (i : Fin (m+1)) (hi : i.val<m)
    {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    trueInteriorDissipation i q ρ ≤ trueInteriorDissipation i.castSucc q ρ := by
  unfold trueInteriorDissipation
  rw [sum_endChart]
  apply Finset.sum_le_sum
  intro u _
  simp only [insideLegal_extend i hi,setBit_castSucc_extend]
  by_cases H : insideLegal i u = true
  · simp only [H, ↓reduceIte,Fintype.sum_bool]
    have hf := prefixLaw_sum_snoc ρ (setBit i false u)
    have ht := prefixLaw_sum_snoc ρ (setBit i true u)
    rw [Fintype.sum_bool] at hf ht
    rw [← hf,← ht,mul_add,mul_add]
    exact flowEntropy_merge
      (mul_pos hq (prefixLaw_pos _ hq hQ ρ hρ _))
      (mul_pos hq (prefixLaw_pos _ hq hQ ρ hρ _))
      (mul_pos (sub_pos.mpr hQ) (prefixLaw_pos _ hq hQ ρ hρ _))
      (mul_pos (sub_pos.mpr hQ) (prefixLaw_pos _ hq hQ ρ hρ _))
  · simp [H]

#print axioms actualInterior_dissipation_monotone
end FA1FFront
