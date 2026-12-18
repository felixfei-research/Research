import FA1FRemoteBlockCompactness
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

def siteDissipation (m i : ℕ) (q : ℝ) (ρ : Measure State) : ℝ :=
  -(∫ x,localEntropy (m+1) i q ρ x ∂ρ)

lemma siteDissipation_nonneg {m i : ℕ} (hi : i<m) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    0≤siteDissipation m i q ρ := by
  let j : Fin (m+1) := ⟨i,by omega⟩
  change 0 ≤ -(∫ x,localEntropy (m+1) j.val q ρ x ∂ρ)
  rw [trueInteriorDissipation_exact j hi hq hQ ρ hρ]
  apply Finset.sum_nonneg
  intro u _
  split
  · exact flowEntropy_nonneg (mul_pos hq (prefixLaw_pos _ hq hQ ρ hρ _))
      (mul_pos (sub_pos.mpr hQ) (prefixLaw_pos _ hq hQ ρ hρ _))
  · exact le_rfl

lemma siteDissipation_step {m i : ℕ} (hi : i<m) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    siteDissipation m i q ρ ≤ siteDissipation (m+1) i q ρ := by
  let j : Fin (m+1) := ⟨i,by omega⟩
  change -(∫ x,localEntropy (m+1) j.val q ρ x ∂ρ) ≤
    -(∫ x,localEntropy (m+2) j.castSucc.val q ρ x ∂ρ)
  rw [trueInteriorDissipation_exact j hi hq hQ ρ hρ,
    trueInteriorDissipation_exact j.castSucc (hi.trans (Nat.lt_succ_self _)) hq hQ ρ hρ]
  exact actualInterior_dissipation_monotone j hi hq hQ ρ hρ

lemma siteDissipation_later {m i : ℕ} (hi : i<m) (l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    siteDissipation m i q ρ ≤ siteDissipation (m+l) i q ρ := by
  induction l with
  | zero => simp
  | succ l ih =>
      exact ih.trans (siteDissipation_step (by omega : i<m+l) hq hQ ρ hρ)

lemma actualBulkEntropy_as_sum (m : ℕ) (q : ℝ) (ρ : Measure State) :
    actualBulkEntropy m q ρ = ∑ i ∈ Finset.range m, siteDissipation m i q ρ := by
  unfold actualBulkEntropy siteDissipation
  rw [Finset.sum_neg_distrib]

def actualRemoteSiteEntropy (j l : ℕ) (q : ℝ) (ρ : Measure State) : ℝ :=
  ∑ k ∈ Finset.range l, siteDissipation (j+l) (j+k) q ρ

/-- The sum of true stationary interior entropy productions in every fixed-length
block tends to zero as that block recedes, measuring in the actual larger prefix
including the site's far neighbour. -/
theorem actualRemoteSiteEntropy_tendsto (l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    Tendsto (fun j=>actualRemoteSiteEntropy j l q ρ) atTop (𝓝 0) := by
  let B := fun m => actualBulkEntropy m q ρ
  have hB : BddAbove (Set.range B) :=
    ⟨2 + FA1F.theta (1-q) + max (-Real.log q) (-Real.log (1-q)),
      fun _ ⟨m,hm⟩ => by rw [← hm]; exact actualBulk_entropy_uniform m hq hQ ρ hρ⟩
  have ht := tendsto_atTop_ciSup (actualBulkEntropy_monotone hq hQ ρ hρ) hB
  change Tendsto B atTop (𝓝 (⨆ m, B m)) at ht
  have ht' : Tendsto (fun m => B (m+l)) atTop (𝓝 (⨆ m, B m)) :=
    ht.comp (tendsto_add_atTop_nat l)
  have hd : Tendsto (fun m => B (m+l)-B m) atTop (𝓝 0) := by simpa using ht'.sub ht
  apply squeeze_zero _ _ hd
  · intro j
    exact Finset.sum_nonneg (fun k hk=>siteDissipation_nonneg
      (by have := Finset.mem_range.mp hk; omega : j+k<j+l) hq hQ ρ hρ)
  · intro j
    change actualRemoteSiteEntropy j l q ρ ≤ actualBulkEntropy (j+l) q ρ - actualBulkEntropy j q ρ
    rw [actualBulkEntropy_as_sum,actualBulkEntropy_as_sum,Finset.sum_range_add]
    unfold actualRemoteSiteEntropy
    have H : (∑ i ∈ Finset.range j, siteDissipation j i q ρ) ≤
        ∑ i ∈ Finset.range j, siteDissipation (j+l) i q ρ := by
      apply Finset.sum_le_sum
      intro i hi
      exact siteDissipation_later (Finset.mem_range.mp hi) l hq hQ ρ hρ
    linarith only [H]

#print axioms actualRemoteSiteEntropy_tendsto
end FA1FFront
