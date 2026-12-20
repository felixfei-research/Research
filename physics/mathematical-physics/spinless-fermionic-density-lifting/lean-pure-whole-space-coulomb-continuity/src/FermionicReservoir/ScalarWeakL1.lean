import FermionicReservoir.ScalarWeakFundamental

/-!
# Actual continuous primitive and norm bound for scalar W¹,¹(ℝ)

This specializes the additive-constant theorem to globally integrable
input. The infinite measure of a half-line forces the constant to be
zero, yielding an exact continuous representative with uniform bound.
-/

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace FermionicReservoir

private theorem weakPrimitive_neg_nat_limit {j : ℝ → ℝ} (hj : Integrable j volume) :
    Tendsto (fun n : ℕ => weakPrimitive j (-(n : ℝ))) atTop (𝓝 0) := by
  have ha : Antitone (fun n : ℕ => Iic (-(n : ℝ))) := by
    intro m n hmn x hx
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    change x ≤ -(n : ℝ) at hx
    change x ≤ -(m : ℝ)
    exact hx.trans (neg_le_neg hmn')
  have hnone : (⋂ n : ℕ, Iic (-(n : ℝ))) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Iic, mem_empty_iff_false]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      linarith [hx n]
    · exact False.elim
  have hh := tendsto_setIntegral_of_antitone (f := j) (μ := volume)
    (fun _ => measurableSet_Iic) ha ⟨0, hj.integrableOn⟩
  simpa [weakPrimitive, hnone] using hh

private theorem weakPrimitive_abs_le_normPrimitive (j : ℝ → ℝ) (t : ℝ) :
    |weakPrimitive j t| ≤ weakPrimitive (fun s => ‖j s‖) t := by
  unfold weakPrimitive
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := (volume : Measure ℝ).restrict (Iic t)) j)

private theorem weakPrimitive_mono_of_nonneg {j : ℝ → ℝ} (hj : Integrable j volume)
    (h : ∀ s, 0 ≤ j s) : Monotone (weakPrimitive j) := by
  intro a b hab
  exact setIntegral_mono_set hj.integrableOn (Eventually.of_forall h)
    (ae_of_all _ (Set.Iic_subset_Iic.mpr hab))

theorem scalarWeakDerivative_L1_actual_primitive (u j : ℝ → ℝ) (huM : Measurable u)
    (hu : Integrable u volume) (hj : Integrable j volume) (hd : ScalarWeakDerivative u j) :
    u =ᵐ[volume] weakPrimitive j := by
  obtain ⟨C, hC⟩ := scalarWeakDerivative_continuous_representative
    u j huM hu.locallyIntegrable hj hd
  by_cases hzero : C = 0
  · simpa only [hzero, add_zero] using hC
  · have hp : 0 < |C|/2 := half_pos (abs_pos.mpr hzero)
    have hlim := weakPrimitive_neg_nat_limit hj.norm
    have ht : ∀ᶠ n : ℕ in atTop, weakPrimitive (fun s => ‖j s‖) (-(n : ℝ)) < |C|/2 :=
      (tendsto_order.1 hlim).2 _ hp
    obtain ⟨N, hN⟩ := ht.exists
    let A := Iic (-(N : ℝ))
    let B := {x : ℝ | |C|/2 ≤ |u x|}
    have hAB : A ≤ᵐ[volume] B := by
      filter_upwards [hC] with x hx
      intro hAx
      have hb : |weakPrimitive j x| < |C|/2 := by
        exact ((weakPrimitive_abs_le_normPrimitive j x).trans
          (weakPrimitive_mono_of_nonneg hj.norm (fun s => norm_nonneg _) hAx)).trans_lt hN
      have hce : C = u x - weakPrimitive j x := by
        change u x = weakPrimitive j x + C at hx
        linarith
      have htri : |C| ≤ |u x| + |weakPrimitive j x| := by
        rw [hce, sub_eq_add_neg]
        simpa only [abs_neg] using abs_add_le (u x) (-weakPrimitive j x)
      exact le_of_lt (by change |C|/2 < |u x|; linarith)
    have hFin : volume B < ∞ := by
      simpa only [B, Real.norm_eq_abs] using hu.norm.measure_ge_lt_top hp
    have hInf : (volume : Measure ℝ) A = ∞ := Real.volume_Iic
    have hm := measure_mono_ae hAB
    rw [hInf] at hm
    exact False.elim ((not_lt_of_ge hm) hFin)

theorem scalarWeakDerivative_L1_uniform_bound (u j : ℝ → ℝ) (huM : Measurable u)
    (hu : Integrable u volume) (hj : Integrable j volume) (hd : ScalarWeakDerivative u j) :
    ∃ g : ℝ → ℝ, Continuous g ∧ u =ᵐ[volume] g ∧ (∀ t, |g t| ≤ ∫ s, ‖j s‖) := by
  refine ⟨weakPrimitive j, weakPrimitive_continuous hj,
    scalarWeakDerivative_L1_actual_primitive u j huM hu hj hd, ?_⟩
  intro t
  exact (weakPrimitive_abs_le_normPrimitive j t).trans
    (setIntegral_le_integral hj.norm (Eventually.of_forall fun s => norm_nonneg _))

end FermionicReservoir
