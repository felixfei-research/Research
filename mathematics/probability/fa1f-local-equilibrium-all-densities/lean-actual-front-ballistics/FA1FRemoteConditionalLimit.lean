import FA1FRemoteExpectedEnergy
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

lemma nonempty_product_mass_pos (l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1) :
    0 < 1-prefixReference q (healthyBlock : FiniteState (l+1)) := by
  classical
  have H : (∑ v : FiniteState (l+1), prefixReference q v)=1 := blockProductNorm_eq q
  have H' := Finset.sum_erase_add (s:=Finset.univ) (prefixReference q)
    (Finset.mem_univ (healthyBlock : FiniteState (l+1)))
  rw [H] at H'
  rw [← eq_sub_of_add_eq H']
  apply Finset.sum_pos (fun u _=>prefixReference_pos hq hQ u)
  refine ⟨fun _=>true,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩⟩
  intro H0
  exact Bool.noConfusion (congrFun H0 (0 : Fin (l+1)))

lemma remoteMixture_nonneg (l : ℕ) {q w : ℝ} (hq : 0<q) (hQ : q<1) (hw : 0≤w) (hW : w≤1)
    (u : FiniteState (l+1)) : 0≤remoteMixture q w u := by
  unfold remoteMixture
  split
  · exact hw
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hW) (prefixReference_pos hq hQ u).le)
      (nonempty_product_mass_pos l hq hQ).le

lemma remoteMixture_sum_one (l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1) (w : ℝ) :
    (∑ u : FiniteState (l+1), remoteMixture q w u)=1 := by
  classical
  let h : FiniteState (l+1) := healthyBlock
  have H : (∑ v : FiniteState (l+1), prefixReference q v)=1 := blockProductNorm_eq q
  have HP := Finset.sum_erase_add (s:=Finset.univ) (prefixReference q) (Finset.mem_univ h)
  have HM := Finset.sum_erase_add (s:=Finset.univ) (remoteMixture q w) (Finset.mem_univ h)
  rw [H] at HP
  rw [← HM]
  have E : (∑ v∈(Finset.univ.erase h), remoteMixture q w v) =
      ((1-w)*(∑ v∈(Finset.univ.erase h), prefixReference q v)) /
        (1-prefixReference q h) := by
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u hu
    exact if_neg (Finset.mem_erase.mp hu).1
  rw [E,eq_sub_of_add_eq HP, mul_div_cancel_right₀ _ (nonempty_product_mass_pos l hq hQ).ne']
  have Eh : remoteMixture q w h = w := if_pos rfl
  rw [Eh]
  ring

lemma remoteDistance_le_two (l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (π : FiniteState (l+1) → ℝ) (hπ : ∀ u,0≤π u) (hs : ∑ u,π u=1) :
    remoteDistance q π ≤ 2 := by
  have h1 : π healthyBlock ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun u _=>hπ u) (Finset.mem_univ _)
  unfold remoteDistance
  calc
    _ ≤ ∑ u, (π u+remoteMixture q (π healthyBlock) u) := by
      apply Finset.sum_le_sum
      intro u _
      have H := abs_sub_le (π u) 0 (remoteMixture q (π healthyBlock) u)
      rwa [sub_zero,zero_sub,abs_neg,abs_of_nonneg (hπ u),
        abs_of_nonneg (remoteMixture_nonneg l hq hQ (hπ _) h1 u)] at H
    _ = _ := by rw [Finset.sum_add_distrib,hs,remoteMixture_sum_one l hq hQ]; norm_num

def actualExpectedRemoteDistance (j l : ℕ) (q : ℝ) (ρ : Measure State) : ℝ :=
  ∑ a : FiniteState j, prefixLaw ρ a * remoteDistance q (remoteConditional (l:=l) ρ a)

/-- Conditional remote equilibrium (2) for any fixed nonempty block
under the actual stationary front law. The distance is twice total variation. -/
theorem actual_conditional_remote_equilibrium (l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    Tendsto (fun j => actualExpectedRemoteDistance j (l+1) q ρ) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall (fun _=>ha.trans_le ?_),fun ε hε => ?_⟩
  · exact Finset.sum_nonneg (fun u _=>mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg (fun _ _=>abs_nonneg _)))
  obtain ⟨δ,hδ,hδH⟩ := remote_small_energy_implies_mixture (n:=l+1) hq hQ (show 0<ε/2 by linarith)
  have HD := actualExpectedRemoteEnergy_tendsto l hq hQ ρ hρ
  have HE : 0 < ε/2 / (2/δ) := div_pos (by linarith) (div_pos (by norm_num) hδ)
  filter_upwards [HD.eventually_lt_const HE] with j hj
  have H (a : FiniteState j) :
      remoteDistance q (remoteConditional (l:=l+1) ρ a) ≤
        ε/2 + (2/δ)*remoteDirichlet q (remoteConditional (l:=l+1) ρ a) := by
    let π := remoteConditional (l:=l+1) ρ a
    have hπ (u) : 0≤π u := (remoteConditional_pos hq hQ ρ hρ a u).le
    have hs : ∑ u,π u=1 := remoteConditional_normalized hq hQ ρ hρ a
    by_cases h : remoteDirichlet q π < δ
    · exact (hδH π hπ hs h).le.trans (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg (by norm_num) hδ.le) (remoteDirichlet_nonneg q π)))
    · have H₂ := remoteDistance_le_two l hq hQ π hπ hs
      have H₃ : 2 ≤ (2/δ)*remoteDirichlet q π := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (by norm_num)
      exact H₂.trans (H₃.trans (le_add_of_nonneg_left (by linarith)))
  have hnorm : (∑ a : FiniteState j, prefixLaw ρ a)=1 := by
    simpa using (prefix_integral_exact (fun _ : FiniteState j => (1:ℝ)) ρ).symm
  calc
    _ ≤ ∑ a : FiniteState j, prefixLaw ρ a *
        (ε/2 + (2/δ)*remoteDirichlet q (remoteConditional (l:=l+1) ρ a)) :=
      Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (H a) ENNReal.toReal_nonneg)
    _ = ε/2 + (2/δ)*actualExpectedRemoteEnergy j (l+1) q ρ := by
      simp_rw [mul_add,Finset.sum_add_distrib,mul_left_comm _ (2/δ),← Finset.mul_sum,
        ← Finset.sum_mul,hnorm,one_mul,actualExpectedRemoteEnergy]
    _ < ε := by
      have H' := (lt_div_iff₀' (div_pos (by norm_num : 0<(2:ℝ)) hδ)).mp hj
      linarith only [H']

#print axioms actual_conditional_remote_equilibrium
end FA1FFront
