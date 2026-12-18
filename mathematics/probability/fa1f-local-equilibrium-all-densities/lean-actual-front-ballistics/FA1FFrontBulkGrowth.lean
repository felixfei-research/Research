import FA1FFrontFlowMarginal
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace FA1FFront

lemma setBit_last_eq {m : ℕ} (s : Bool) (u : FiniteState m) :
    setBit (Fin.last m) s u = Fin.snoc u s := by
  funext j
  refine Fin.succAboveCases (Fin.last m) ?_ (fun k => ?_) j
  · rw [setBit_apply_same,Fin.snoc_last]
  · rw [setBit_apply_succAbove,Fin.succAbove_last,Fin.snoc_castSucc]

lemma lastInteriorLegality (m : ℕ) (u : FiniteState m) (r : Bool) :
    insideLegal (Fin.last m).castSucc (Fin.snoc u r)=canEnd u r := by
  unfold insideLegal
  rw [setBit_castSucc_extend,setBit_last_eq]
  let x := extendState (m+2) (Fin.snoc (Fin.snoc u false) r)
  have E : restrictState m x=u := by
    funext j
    have Hj : j.val<m+2 := by omega
    change extendState (m+2) (Fin.snoc (Fin.snoc u false) r) j.val = u j
    unfold extendState
    rw [dif_pos Hj]
    change @Fin.snoc (m+1) (fun _ => Bool) (@Fin.snoc m (fun _ => Bool) u false) r j.castSucc.castSucc = u j
    rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
  have Er : x (m+1)=r := by
    unfold x extendState
    rw [dif_pos (Nat.lt_succ_self (m+1))]
    exact Fin.snoc_last _ _
  calc
    _ = legal x m := rfl
    _ = _ := by rw [← E,← Er,canEnd_actual]

theorem nextPrefixEndpointDissipation_true (m : ℕ) (q : ℝ) (ρ : Measure State) :
    nextPrefixEndpointDissipation m q ρ = trueInteriorDissipation (Fin.last m).castSucc q ρ := by
  unfold nextPrefixEndpointDissipation trueInteriorDissipation
  rw [Fintype.sum_prod_type, sum_endChart]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro r _
  rw [lastInteriorLegality,setBit_castSucc_extend,setBit_castSucc_extend,setBit_last_eq,setBit_last_eq]
  unfold enabledOutMass enabledInMass
  split <;> simp_all

theorem actualBulk_growth (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    actualBulkEntropy m q ρ + nextPrefixEndpointDissipation m q ρ ≤
      actualBulkEntropy (m+1) q ρ := by
  unfold actualBulkEntropy
  rw [← Finset.sum_neg_distrib,← Finset.sum_neg_distrib,Finset.sum_range_succ]
  rw [nextPrefixEndpointDissipation_true,
    ← trueInteriorDissipation_exact (Fin.last m).castSucc (Nat.lt_succ_self m) hq hQ ρ hρ]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i hi
  let j : Fin (m+1) := ⟨i,(Finset.mem_range.mp hi).trans (Nat.lt_succ_self _)⟩
  change -(∫ x,localEntropy (m+1) j.val q ρ x ∂ρ) ≤ -(∫ x,localEntropy (m+2) j.castSucc.val q ρ x ∂ρ)
  rw [trueInteriorDissipation_exact j (Finset.mem_range.mp hi) hq hQ ρ hρ,
    trueInteriorDissipation_exact j.castSucc ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self m)) hq hQ ρ hρ]
  exact actualInterior_dissipation_monotone j (Finset.mem_range.mp hi) hq hQ ρ hρ

#print axioms actualBulk_growth
end FA1FFront
