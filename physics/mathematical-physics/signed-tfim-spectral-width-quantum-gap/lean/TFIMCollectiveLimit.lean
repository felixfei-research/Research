import TFIMCollectiveProbe
import Mathlib.Analysis.SpecificLimits.Normed

namespace SignedTFIM
open Filter
open scoped Topology

/-- The exact finite-spin Dicke hopping, scaled by √N, converges at each fixed excitation. -/
theorem dickeEdge_scaled_tendsto (k : ℕ) :
    Tendsto (fun N : ℕ => dickeEdge N k / Real.sqrt (N:ℝ))
      atTop (𝓝 (Real.sqrt ((k+1:ℕ):ℝ))) := by
  have hN : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hkN : Tendsto (fun N : ℕ => (k:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp hN).const_mul (k:ℝ)
  have hQ : Tendsto (fun N : ℕ => ((k+1:ℕ):ℝ)*(1-(k:ℝ)/(N:ℝ))) atTop
    (𝓝 ((k+1:ℕ):ℝ)) := by
    simpa only [sub_zero,mul_one] using ((tendsto_const_nhds (x := (1:ℝ))).sub hkN).const_mul ((k+1:ℕ):ℝ)
  have hS : Tendsto (fun N : ℕ => Real.sqrt (((k+1:ℕ):ℝ)*(1-(k:ℝ)/(N:ℝ)))) atTop
    (𝓝 (Real.sqrt ((k+1:ℕ):ℝ))) := (Real.continuous_sqrt.tendsto _).comp hQ
  apply hS.congr'
  filter_upwards [eventually_ge_atTop (k+1)] with N hNk
  have hkN' : k ≤ N := by omega
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  unfold dickeEdge
  rw [← Real.sqrt_div (by positivity), Nat.cast_sub hkN']
  congr 1
  field_simp

#print axioms dickeEdge_scaled_tendsto

noncomputable def oscillatorEdge (k : ℕ) : ℝ := Real.sqrt ((k+1:ℕ):ℝ)

theorem shiftedDickeCoeffs_tendsto (f : ℕ → ℝ) (K k : ℕ) :
    Tendsto (fun N : ℕ => shiftedDickeCoeffs (scaledDickeEdge N) f K k) atTop
      (𝓝 (shiftedDickeCoeffs oscillatorEdge f K k)) := by
  have he (j) : Tendsto (fun N : ℕ => scaledDickeEdge N j) atTop (𝓝 (oscillatorEdge j)) :=
    dickeEdge_scaled_tendsto j
  unfold shiftedDickeCoeffs
  by_cases h0 : k=0 <;> by_cases h1 : k<K
  · simpa only [if_pos h0,if_pos h1,zero_add] using (he k).mul_const (f (k+1))
  · simpa only [if_pos h0,if_neg h1,zero_add] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  · simpa only [if_neg h0,if_pos h1] using
      ((he (k-1)).mul_const (f (k-1))).add ((he k).mul_const (f (k+1)))
  · simpa only [if_neg h0,if_neg h1,add_zero] using (he (k-1)).mul_const (f (k-1))

noncomputable def oscillatorTrialEnergy (η w : ℝ) (K : ℕ) (f : ℕ → ℝ) :=
  2*η*(∑ k ∈ Finset.range (K+1), (k:ℝ)*(f k)^2) -
    w/2*(∑ k ∈ Finset.range (K+2), (shiftedDickeCoeffs oscillatorEdge f K k)^2)

/-- Every fixed finitely supported excitation wave has the correct many-spin energy limit. -/
theorem collective_spinDickeTrial_energy_tendsto (η w : ℝ) (K : ℕ) (f : ℕ → ℝ) :
    Tendsto (fun N : ℕ =>
      quadratic (tfimMatrix (collectiveInteraction (Fin N) w) (fun _ => 0) (fun _ => η))
        (spinWalshTransform (spinDickeTrial N f K)) +
      η*(N:ℝ)*(∑ k ∈ Finset.range (K+1), (f k)^2)) atTop
        (𝓝 (oscillatorTrialEnergy η w K f)) := by
  have hsum : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (K+2), (shiftedDickeCoeffs (scaledDickeEdge N) f K k)^2)
      atTop (𝓝 (∑ k ∈ Finset.range (K+2), (shiftedDickeCoeffs oscillatorEdge f K k)^2)) := by
    exact tendsto_finset_sum _ (fun _ _ => (shiftedDickeCoeffs_tendsto f K _).pow 2)
  unfold oscillatorTrialEnergy
  have hh := (tendsto_const_nhds (x := 2*η*(∑ k ∈ Finset.range (K+1), (k:ℝ)*(f k)^2))).sub (hsum.const_mul (w/2))
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (K+1)] with N hN
  exact (collective_spinDickeTrial_energy N K hN η w f).symm

#print axioms collective_spinDickeTrial_energy_tendsto
end SignedTFIM
