import AABPoissonAuxiliaryLimit
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 750000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def poissonAuxRandomizedExpected {R : Type*} [MeasurableSpace R] (ρ : Measure R)
    {n : ℕ} (K : ℕ) (h M A : ℝ) (D : R→PoissonVirtualRule n) : ℝ :=
  ∫ p : R×PoissonRectangleSample (CheapPhysicalOffer n),
    genuinePoissonAuxCost K h M A (D p.1) p.2 ∂ρ.prod (poissonAuxLaw n h M)

theorem poissonAux_independent_seed_no_benefit {R : Type*} [MeasurableSpace R]
    (ρ : Measure R) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 2≤n) (K : ℕ) (hK : 1≤K)
    {h M A : ℝ} (hh : 0<h) (hM : 0<M) (hA : 0≤A)
    (D : R→PoissonVirtualRule n) (hD : ∀ a, TapeMeasurablePoissonRule (D a))
    (hm : Measurable (fun p : R×PoissonRectangleSample (CheapPhysicalOffer n) =>
      genuinePoissonAuxCost K h M A (D p.1) p.2)) :
    genuinePoissonAuxValue K n h M A ≤ poissonAuxRandomizedExpected ρ K h M A D := by
  let m := poissonAuxLaw n h M
  haveI : IsProbabilityMeasure m := poissonAuxLaw_probability hn hh hM
  haveI := cheapPhysicalClockFirstLaw_probability hn hh hM
  let F (p : R×PoissonRectangleSample (CheapPhysicalOffer n)) :=
    genuinePoissonAuxCost K h M A (D p.1) p.2
  let W (s : PoissonRectangleSample (CheapPhysicalOffer n)) :=
    (M/n:ℝ)*((s.1:ℝ)+1)^2+(A+A/n)
  have hmW : Measurable W := by
    intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro k
    change MeasurableSet ((fun _ : Fin k→CheapPhysicalOffer n => (M/n:ℝ)*((k:ℝ)+1)^2+(A+A/n)) ⁻¹' s)
    exact measurable_const hs
  have hW (k : ℕ) (x : Fin k→CheapPhysicalOffer n) :
      ‖W ⟨k,x⟩‖≤(M/n+A+A/n)*((k:ℝ)+1)^2 := by
    have h0 : 0≤(M/n:ℝ)*((k:ℝ)+1)^2+(A+A/n) := by positivity
    have h1 : 0≤(A+A/n)*((k:ℝ)^2+2*k) := by positivity
    unfold W
    dsimp only
    rw [Real.norm_eq_abs,abs_of_nonneg h0]
    nlinarith only [h1]
  have hiW : Integrable W m := poissonRectangleLaw_integrable_of_quadratic _ _ _ hmW (by positivity) hW
  have hB (p : R×PoissonRectangleSample (CheapPhysicalOffer n)) : ‖F p‖≤W p.2 := by
    let b := actualPoissonVirtualReplay K (D p.1) (strictMarkedHistory Prod.fst p.2.2 h)
    let P := poissonPaid K M (D p.1) p.2
    let U : ℝ := A*((virtualComponentCount b:ℝ)-1)/n
    have hT := terminal_gap_at_most_one K (actualPoissonVirtualReplay_valid K hK (D p.1) (strictMarkedHistory Prod.fst p.2.2 h)) hA (by omega : 0<n)
    have hZ : feasible (virtualState b K) := virtualState_feasible K b (by omega)
    have hterm : ‖terminal A (virtualState b K)‖≤A := by
      unfold terminal
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hA (Finset.sum_nonneg (fun i _ => hZ.1 i)))]
      have H : (∑ i,virtualState b K i)≤smallMass K (virtualState b K) := by
        unfold smallMass
        apply Finset.sum_le_sum
        intro i _
        apply le_mul_of_one_le_left (hZ.1 i)
        rw [Nat.cast_add,Nat.cast_one]
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left (H.trans hZ.2) hA).trans_eq (mul_one _)
    have hU : ‖U‖≤A+A/n := by
      have He : U=terminal A (virtualState b K) + (U-terminal A (virtualState b K)) := by ring
      nth_rw 1 [He]
      refine (norm_add_le _ _).trans (add_le_add hterm ?_)
      rw [norm_sub_rev,Real.norm_eq_abs]
      exact hT
    change ‖P+U‖≤W p.2
    exact (norm_add_le _ _).trans (add_le_add (poissonPaid_norm_bound K hM.le (D p.1) p.2.1 p.2.2) hU)
  have hiF : Integrable F (ρ.prod m) := Integrable.mono
    ((measurePreserving_snd (μ:=ρ) (ν:=m)).integrable_comp_of_integrable hiW) hm.aestronglyMeasurable
      (ae_of_all _ (fun p => (hB p).trans (by simpa [Real.norm_eq_abs] using le_abs_self (W p.2))))
  have hb := (genuinePoissonAuxCosts_valid hn K hK hh hM hA).2
  have hX (a : R) : genuinePoissonAuxValue K n h M A≤poissonAuxExpected K h M A (D a) :=
    csInf_le hb ⟨D a,hD a,rfl⟩
  have H := integral_mono (integrable_const (μ:=ρ) (genuinePoissonAuxValue K n h M A))
    hiF.integral_prod_left hX
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at H
  change _≤∫ p,F p ∂ρ.prod m
  rw [integral_prod _ hiF]
  exact H

#print axioms poissonAux_independent_seed_no_benefit
end AABFluid
