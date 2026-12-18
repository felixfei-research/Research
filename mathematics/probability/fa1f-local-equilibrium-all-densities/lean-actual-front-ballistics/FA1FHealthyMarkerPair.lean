import FA1FHealthyMarkerCorrelation
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

lemma markerLocal_prefix (i l : ℕ) (q : ℝ) :
    prefixObservable (i+l+2) (markerLocal (i+1) l q) := by
  intro x y h
  apply markerLocal_depends_window
  funext k
  exact h _ (by have := k.isLt; omega)

def markerLocalObs (i l : ℕ) (q : ℝ) : FrontContinuumObs :=
  BoundedContinuousFunction.mkOfCompact
    ⟨markerLocal (i+1) l q,continuous_of_prefixObservable (markerLocal_prefix i l q)⟩

def markerLocalCorr (i j l : ℕ) (q : ℝ) (ρ : Measure State) : ℝ :=
  ∫ x,markerLocal (i+1) l q x * markerLocal (j+1) l q x ∂ρ

lemma markerLocalCorr_comm (i j l : ℕ) (q : ℝ) (ρ : Measure State) :
    markerLocalCorr i j l q ρ = markerLocalCorr j i l q ρ := by
  unfold markerLocalCorr
  simp_rw [mul_comm]

lemma markerLocalCorr_abs_le (i j l : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] :
    |markerLocalCorr i j l q ρ|≤(l:ℝ)^2 := by
  unfold markerLocalCorr
  apply abs_integral_le_integral_abs.trans
  let g := markerLocalObs i l q * markerLocalObs j l q
  have H := integral_mono ((obsAbs g).integrable ρ) (integrable_const ((l:ℝ)^2)) (fun x => by
    change |markerLocal (i+1) l q x * markerLocal (j+1) l q x|≤(l:ℝ)^2
    rw [abs_mul,pow_two]
    exact mul_le_mul (markerLocal_abs_le _ _ hq hQ x) (markerLocal_abs_le _ _ hq hQ x)
      (abs_nonneg _) (Nat.cast_nonneg l))
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using H

theorem markerLocalCorr_separated_bound (i j l : ℕ) (hij : i+l+2≤j) {q : ℝ}
    (hq : 0<q) (hQ : q<1) (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    |markerLocalCorr i j l q ρ| ≤ (l:ℝ)*l*actualExpectedRemoteDistance j (l+2) q ρ := by
  let κ (a : FiniteState j) := markerLocal (i+1) l q (extendState j a)
  have H (x : State) : markerLocal (i+1) l q x=κ (restrictState j x) :=
    (markerLocal_prefix i l q _ _ (fun k hk=>extend_restrict_eq x (hk.trans_le hij))).symm
  unfold markerLocalCorr
  simp_rw [H]
  exact markerLocal_early_test_bound j l hq hQ ρ hρ κ (Nat.cast_nonneg l)
    (fun _=>markerLocal_abs_le _ _ hq.le hQ.le _)

theorem actual_healthy_local_correlations_decay (l : ℕ) {q : ℝ}
    (hq : 0<q) (hQ : q<1) (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ J : ℕ, ∀ i j : ℕ, J≤j → (i+l+2 ≤ j ∨ j+l+2 ≤ i) →
      |markerLocalCorr i j l q ρ|<ε := by
  have T : Tendsto (fun j => (l:ℝ)*l*actualExpectedRemoteDistance j (l+2) q ρ)
      atTop (𝓝 0) := by
    simpa using (actual_conditional_remote_equilibrium (l+1) hq hQ ρ hρ).const_mul ((l:ℝ)*l)
  obtain ⟨J,HJ⟩ := (eventually_atTop.mp (T.eventually_lt_const hε))
  refine ⟨J,fun i j hj h => ?_⟩
  rcases h with h|h
  · exact (markerLocalCorr_separated_bound i j l h hq hQ ρ hρ).trans_lt (HJ j hj)
  · rw [markerLocalCorr_comm]
    exact (markerLocalCorr_separated_bound j i l h hq hQ ρ hρ).trans_lt (HJ i (by omega))

#print axioms actual_healthy_local_correlations_decay
end FA1FFront
