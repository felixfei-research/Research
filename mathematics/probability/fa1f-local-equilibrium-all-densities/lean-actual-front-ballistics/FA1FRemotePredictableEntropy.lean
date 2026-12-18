import FA1FRemoteLastBit
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

lemma prefixLaw_sum_all (j : ℕ) (ρ : Measure State) [IsProbabilityMeasure ρ] :
    (∑ a : FiniteState j, prefixLaw ρ a)=1 := by
  simpa using (prefix_integral_exact (fun _ : FiniteState j => (1:ℝ)) ρ).symm

lemma lastBitEntropy_global_modulus (l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ π : FiniteState (l+1) → ℝ,
      (∀ u,0≤π u) → (∑ u,π u=1) →
      |lastBitEntropy q π-lastBitEntropy (l:=l) q (remoteMixture q (π healthyBlock))| ≤
        ε+C*remoteDistance q π := by
  classical
  let K : Set (FiniteState (l+1) → ℝ) := Set.Icc (fun _=>0) (fun _=>1)
  have hK : IsCompact K := isCompact_Icc
  have HC := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (continuous_lastBitEntropy q).continuousOn) ε hε
  obtain ⟨δ,hδ,H⟩ := HC
  obtain ⟨M,HM⟩ := (hK.image (continuous_lastBitEntropy q).abs).bddAbove
  let C := (2*(max M 0)+1)/δ
  have hc : 0<C := div_pos (by have := le_max_right M 0; linarith) hδ
  refine ⟨C,hc,fun π hπ hsum => ?_⟩
  have hb (π : FiniteState (l+1) → ℝ) (hp : ∀ u,0≤π u) (hs : ∑ u,π u=1) : π∈K := by
    refine ⟨hp,?_⟩
    intro u
    rw [← hs]
    exact Finset.single_le_sum (fun i _=>hp i) (Finset.mem_univ _)
  let mix : FiniteState (l+1) → ℝ := remoteMixture q (π healthyBlock)
  have hπK := hb π hπ hsum
  have hmixK := hb mix (remoteMixture_nonneg l hq hQ (hπ _) (hπK.2 _))
    (remoteMixture_sum_one l hq hQ _)
  by_cases hd : remoteDistance q π < δ
  · have hd₀ : 0≤remoteDistance q π := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
    have Hd : dist π mix ≤ remoteDistance q π :=
      (dist_pi_le_iff hd₀).mpr (fun i => by
        rw [Real.dist_eq]
        exact Finset.single_le_sum (f:=fun u=>|π u-mix u|)
          (fun _ _=>abs_nonneg _) (Finset.mem_univ i))
    have hE := H π hπK mix hmixK (Hd.trans_lt hd)
    rw [Real.dist_eq] at hE
    exact hE.le.trans (le_add_of_nonneg_right (mul_nonneg hc.le hd₀))
  · have hπM : |lastBitEntropy q π| ≤ max M 0 := (HM ⟨π,hπK,rfl⟩).trans (le_max_left _ _)
    have hmixM : |lastBitEntropy q mix| ≤ max M 0 := (HM ⟨mix,hmixK,rfl⟩).trans (le_max_left _ _)
    have hCm : 2*(max M 0) ≤ C*remoteDistance q π := by
      have hE : C*δ=2*(max M 0)+1 := div_mul_cancel₀ _ hδ.ne'
      have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hd) hc.le
      linarith only [hE,hh]
    have hh := abs_sub_le (lastBitEntropy q π) 0 (lastBitEntropy q mix)
    rw [sub_zero,zero_sub,abs_neg] at hh
    exact hh.trans (by linarith only [hπM,hmixM,hCm,hε])

/-- In mean under the actual stationary front law, replacing the last-bit
conditional entropy by the last-bit entropy of the exact local mixture
makes a vanishing error. The estimate also controls any predictable weight
with absolute value at most one. -/
theorem actual_remote_entropy_replacement_tendsto (l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    Tendsto (fun j => ∑ a : FiniteState j, prefixLaw ρ a *
      |lastBitEntropy (l:=l) q (remoteConditional ρ a) -
       lastBitEntropy (l:=l) q (remoteMixture q (remoteConditional (l:=l+1) ρ a healthyBlock))|)
      atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall (fun _=>ha.trans_le
      (Finset.sum_nonneg (fun _ _=>mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)))),
    fun ε hε => ?_⟩
  obtain ⟨C,hC,H⟩ := lastBitEntropy_global_modulus l hq hQ (show 0<ε/2 by linarith)
  have HT := actual_conditional_remote_equilibrium l hq hQ ρ hρ
  filter_upwards [HT.eventually_lt_const (div_pos (show 0<ε/2 by linarith) hC)] with j hj
  calc
    _ ≤ ∑ a : FiniteState j, prefixLaw ρ a * (ε/2 + C*remoteDistance q (remoteConditional (l:=l+1) ρ a)) := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      exact H _ (fun u=>(remoteConditional_pos hq hQ ρ hρ a u).le)
        (remoteConditional_normalized hq hQ ρ hρ a)
    _ = ε/2 + C*actualExpectedRemoteDistance j (l+1) q ρ := by
      simp_rw [mul_add,Finset.sum_add_distrib,mul_left_comm _ C,← Finset.mul_sum,
        ← Finset.sum_mul,prefixLaw_sum_all,one_mul,actualExpectedRemoteDistance]
    _ < ε := by
      have H' := (lt_div_iff₀' hC).mp hj
      linarith only [H']

#print axioms actual_remote_entropy_replacement_tendsto
end FA1FFront
