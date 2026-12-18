import FA1FHealthyMarkerBalance
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

lemma refreshTerm_marker_abs_le_one (j l i : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) (x : State) :
    |refreshTerm q (healthyAfter j l) x i|≤1 := by
  unfold refreshTerm
  split
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hq,abs_of_nonneg (sub_nonneg.mpr hQ)]
    have H (y : State) : |healthyAfter j l y-healthyAfter j l x|≤1 := by
      obtain ⟨h₁,h₂⟩ := healthyAfter_bounded j l y
      obtain ⟨h₃,h₄⟩ := healthyAfter_bounded j l x
      rw [abs_le]
      constructor <;> linarith
    exact (add_le_add (mul_le_mul_of_nonneg_left (H _) hq)
      (mul_le_mul_of_nonneg_left (H _) (sub_nonneg.mpr hQ))).trans_eq (by ring)
  · simp

lemma markerLocal_abs_le (j l : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) (x : State) :
    |markerLocal j l q x|≤l := by
  unfold markerLocal
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) (fun p _ => refreshTerm_marker_abs_le_one j l _ hq hQ x)).trans_eq
      (by simp)

lemma actual_conditional_window_expectation (j n : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    (κ : FiniteState j→ℝ) (f : FiniteState n→ℝ) :
    (∫ x,κ (restrictState j x)*f (remoteWindow (l:=n) j x) ∂ρ) =
      ∑ a : FiniteState j,prefixLaw ρ a*κ a*∑ v : FiniteState n, remoteConditional ρ a v*f v := by
  let G : FiniteState (j+n) → ℝ := fun v => κ (leftPrefix v)*f (rightBlock (j:=j) v)
  have E (x : State) : κ (restrictState j x)*f (remoteWindow j x)=G (restrictState (j+n) x) := rfl
  simp_rw [E]
  rw [prefix_integral_exact, sum_appendChart (j:=j) (l:=n)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have E1 (u : FiniteState n) : leftPrefix (Fin.append a u)=a := by
    funext i
    exact Fin.append_left a u i
  have E2 (u : FiniteState n) : rightBlock (j:=j) (Fin.append a u)=u := by
    funext i
    exact Fin.append_right a u i
  dsimp only [G]
  rw [E1,E2]
  unfold remoteConditional
  have H := (prefixLaw_pos j hq hQ ρ hρ a).ne'
  field_simp [H]

/-- Every last-window local generator correlation with a bounded observable
of the literal disjoint prior prefix is controlled by the true remote TV error. -/
theorem markerLocal_early_test_bound (j l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    (κ : FiniteState j→ℝ) {C : ℝ} (hC : 0≤C) (hκ : ∀ a,|κ a|≤C) :
    |∫ x,κ (restrictState j x)*markerLocal (j+1) l q x ∂ρ| ≤
      C*l*actualExpectedRemoteDistance j (l+2) q ρ := by
  let g := markerWindowTest l q
  have E (x : State) : markerLocal (j+1) l q x=g (remoteWindow j x) :=
    markerLocal_window_exact j l q x
  simp_rw [E]
  rw [actual_conditional_window_expectation j (l+2) hq hQ ρ hρ κ g]
  unfold actualExpectedRemoteDistance
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  have HP : 0≤prefixLaw ρ a := ENNReal.toReal_nonneg
  let π : FiniteState (l+2) → ℝ := remoteConditional ρ a
  let mix : FiniteState (l+2) → ℝ := remoteMixture q (π healthyBlock)
  change |prefixLaw ρ a*κ a*∑ v, π v*g v|≤C*l*(prefixLaw ρ a*remoteDistance q π)
  have HH : (∑ v, π v*g v)=(∑ v, (π v-mix v)*g v) := by
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    have H := markerWindow_mixture_mean_zero l q (π healthyBlock)
    change (∑ v, mix v*g v)=0 at H
    rw [H,sub_zero]
  have HT : |∑ v, π v*g v| ≤ l*remoteDistance q π := by
    rw [HH]
    unfold remoteDistance
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro v _
    rw [abs_mul,mul_comm (l:ℝ)]
    exact mul_le_mul_of_nonneg_left (markerLocal_abs_le 1 l hq.le hQ.le _) (abs_nonneg _)
  rw [abs_mul,abs_mul,abs_of_nonneg HP]
  exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hκ a) HP) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left HT (mul_nonneg HP hC))).trans_eq (by ring)

#print axioms markerLocal_early_test_bound
end FA1FFront
