import AABPoissonThreshold
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval
noncomputable section
namespace AABFluid
open Classical

def poissonClassRate {n K : ℕ} (b : VirtualPartition n) (j : ActiveType K) : ℝ :=
  ((classEdges b K j).card:ℝ)/(n:ℝ)^2

def poissonIdealControlledFlux {K : ℕ} (z : State K) (θ : ActiveType K→ℝ) (i : Fin K) : ℝ :=
  ∑ j : ActiveType K,classIdealRate z j * θ j * classJump K j i

theorem poissonClassRate_error {n K : ℕ} (hn : 0<n) (b : VirtualPartition n) (j : ActiveType K) :
    |poissonClassRate b j - classIdealRate (virtualState b K) j| ≤ ((K:ℝ)+1/2)/(n:ℝ) := by
  have h0 : 0≤((K:ℝ)+1/2)/(n:ℝ) := by positivity
  obtain ⟨hc,hg,hd⟩ := physical_poisson_normalized_pair_rates (K:=K) b hn
  cases j with
  | inr j => simp [poissonClassRate,classEdges,classIdealRate,hg j,h0] <;> positivity
  | inl ij =>
    obtain ⟨i,j⟩ := ij
    rcases lt_trichotomy i j with h|rfl|h
    · simp [poissonClassRate,classIdealRate,classEdges,h,hc i j h,h0] <;> positivity
    · simpa [poissonClassRate,classIdealRate,classEdges] using hd i
    · have hnlt : ¬i<j := not_lt_of_ge h.le
      have hne : i≠j := h.ne.symm
      simp [poissonClassRate,classIdealRate,classEdges,pairRate,hnlt,hne,h0] <;> positivity

theorem poissonThreshold_flux_exact {n K : ℕ} (hn : 0<n) (hK : 1≤K)
    (θ : ActiveType K→ℝ→ℝ) (i : Fin K) (M t : ℝ)
    (h0 : ∀ j,0≤θ j t) (h1 : ∀ j,θ j t≤M)
    (P : Finset (CheapPhysicalOffer n)) (hP : ∀ z∈P,z.1<t) :
    poissonPhysicalCoordinateFlux (poissonThresholdPolicy θ) i M t P =
      ∑ j : ActiveType K,poissonClassRate (actualPoissonVirtualReplay K (poissonThresholdPolicy θ) P) j *
        θ j t * classJump K j i := by
  rw [poissonPhysicalCoordinateFlux_exact hn hK (poissonThresholdPolicy θ) i M t P hP]
  let b := actualPoissonVirtualReplay K (poissonThresholdPolicy θ) P
  apply Finset.sum_congr rfl
  intro j _
  have H : (∑ e ∈ classEdges b K j, ∫ w in Ioc 0 (M/n),
      poissonAcceptedMark (K:=K) (poissonThresholdPolicy θ) P t e w) =
      ∑ _e ∈ classEdges b K j, θ j t/n := by
    apply Finset.sum_congr rfl
    intro e he
    simp_rw [poissonThresholdPolicy_on_actual_class hK θ P t _ e j he]
    exact (physical_poisson_cutoff_integrals hn (h0 j) (h1 j)).1
  change classJump K j i/n * (∑ e ∈ classEdges b K j, ∫ w in Ioc 0 (M/n),
      poissonAcceptedMark (K:=K) (poissonThresholdPolicy θ) P t e w) = _
  rw [H]
  simp only [Finset.sum_const,nsmul_eq_mul,poissonClassRate]
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp
  ring

theorem poissonClassJump_bound {K : ℕ} (j : ActiveType K) (i : Fin K) :
    |classJump K j i|≤2 := by
  cases j with
  | inl x => exact smallJump_norm_le_two x.1 x.2 i
  | inr x => exact giantJump_norm_le_two x i

theorem poissonThreshold_flux_ideal_error {n K : ℕ} (hn : 0<n) (hK : 1≤K)
    (θ : ActiveType K→ℝ→ℝ) (i : Fin K) {M t : ℝ}
    (h0 : ∀ j,0≤θ j t) (h1 : ∀ j,θ j t≤M)
    (P : Finset (CheapPhysicalOffer n)) (hP : ∀ z∈P,z.1<t) :
    |poissonPhysicalCoordinateFlux (poissonThresholdPolicy θ) i M t P -
      poissonIdealControlledFlux (virtualState (actualPoissonVirtualReplay K (poissonThresholdPolicy θ) P) K)
        (fun j => θ j t) i| ≤ (Fintype.card (ActiveType K):ℝ)*(((K:ℝ)+1/2)/(n:ℝ)*M*2) := by
  have hM : 0≤M := (h0 (Sum.inr ⟨0,by omega⟩)).trans (h1 _)
  rw [poissonThreshold_flux_exact hn hK θ i M t h0 h1 P hP,poissonIdealControlledFlux,← Finset.sum_sub_distrib]
  let b := actualPoissonVirtualReplay K (poissonThresholdPolicy θ) P
  let f (j : ActiveType K) := (poissonClassRate b j - classIdealRate (virtualState b K) j) * θ j t * classJump K j i
  have he (j : ActiveType K) : poissonClassRate b j*θ j t*classJump K j i -
      classIdealRate (virtualState b K) j*θ j t*classJump K j i = f j := by unfold f; ring
  change |∑ j : ActiveType K, (poissonClassRate b j*θ j t*classJump K j i -
    classIdealRate (virtualState b K) j*θ j t*classJump K j i)| ≤ _
  simp_rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have H (j : ActiveType K) : |f j| ≤ ((K:ℝ)+1/2)/(n:ℝ)*M*2 := by
    unfold f
    rw [abs_mul,abs_mul,abs_of_nonneg (h0 j)]
    exact mul_le_mul (mul_le_mul (poissonClassRate_error hn b j) (h1 j) (h0 j) (by positivity))
      (poissonClassJump_bound j i) (abs_nonneg _) (by positivity)
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => H j))

#print axioms poissonThreshold_flux_exact
#print axioms poissonThreshold_flux_ideal_error
end AABFluid
