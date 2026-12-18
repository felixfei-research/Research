import FA1FDriftCesaro
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

lemma weightedHealthyMean_abs (ρ : Measure State) [IsProbabilityMeasure ρ] (l j : ℕ) :
    |weightedHealthyMean l ρ j|≤1 := by
  let f := BoundedContinuousFunction.mkOfCompact
    ⟨healthyAfter (j+1) l,continuous_of_prefixObservable (healthyAfter_prefix (j+1) l)⟩
  have h (x : State) : |vacancyObs x*f x|≤1 := by
    change |frontVacancy x*healthyAfter (j+1) l x|≤1
    unfold frontVacancy
    split
    · rw [one_mul,abs_of_nonneg (healthyAfter_bounded _ _ x).1]
      exact (healthyAfter_bounded _ _ x).2
    · simp
  have H := norm_integral_le_of_norm_le_const (μ:=ρ) (f:=fun x=>vacancyObs x*f x) (C:=1)
    (Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs]; exact h x))
  simpa only [weightedHealthyMean,Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using H

lemma firstPrefixWeight_actual {j : ℕ} (hj : 0<j) (x : State) :
    firstPrefixWeight (restrictState j x)=frontVacancy x := by
  unfold firstPrefixWeight frontVacancy
  rw [extend_restrict_eq x hj]

lemma eventual_shift_entropy_healthy_approximation {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ l : ℕ, ∀ᶠ j : ℕ in atTop,
      |FA1F.entropyIncrement (actualR (j+1+l) ρ) (proposalWeight q) -
        FA1F.theta (1-q)*healthyMean (l+1) ρ j|<ε ∧
      |FA1F.entropyIncrement (actualT (j+1+l) ρ) (proposalWeight q) -
        FA1F.theta (1-q)*weightedHealthyMean (l+1) ρ (j+1)|<ε := by
  obtain ⟨l,Hl⟩ := (actual_remote_entropy_healthy_approximation hq hQ ρ hρ hε).exists
  have H₁ := (tendsto_add_atTop_nat 1).eventually Hl
  have H₂ := (tendsto_add_atTop_nat 2).eventually Hl
  refine ⟨l,?_⟩
  filter_upwards [H₁,H₂] with j H₁ H₂
  constructor
  · have H := H₁ (fun _=>1) (by simp)
    rw [actual_entropyIncrement_remote_exact (j+1) l hq hQ ρ hρ]
    simpa only [mul_one,one_mul,healthyMean] using H
  · have H := H₂ (@firstPrefixWeight (j+2)) (by
      intro a
      unfold firstPrefixWeight
      split <;> norm_num)
    rw [← actual_weighted_entropyIncrement_remote_exact (j+2) l (by omega) hq hQ ρ hρ] at H
    have E : j+2+l-1=j+1+l := by omega
    rw [E] at H
    simp_rw [firstPrefixWeight_actual (show 0<j+2 by omega)] at H
    exact H

/-- The strict sign of the actual invariant drift for every extremal stationary
front law, for the full range 0<q<1. This assembles the actual entropy balance,
conditional remote equilibrium and the actual Cesàro decorrelation. -/
theorem actual_extremal_stationary_drift_pos {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (he : ExtremalStationaryFront q ρ) :
    0 < invariantDrift q ρ := by
  by_contra! hv
  let v := invariantDrift q ρ
  change v≤0 at hv
  have hB : 0<actualBulkEntropy 1 q ρ := by
    apply lt_of_le_of_ne (actualBulkEntropy_nonneg 1 hq hQ ρ he.1)
    intro H
    have E := zero_bulk_one_implies_drift_q_sq hq hQ ρ he.1 H.symm
    change v=q^2 at E
    rw [E] at hv
    exact (pow_pos hq 2).not_ge hv
  let ε := actualBulkEntropy 1 q ρ / 10
  have hε : 0<ε := div_pos hB (by norm_num)
  let θ := FA1F.theta (1-q)
  let p := 1-q
  have hθ : 0≤θ := neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr hQ).le (by linarith))
  have hp : 0≤p := sub_nonneg.mpr hQ.le
  have hpq : p+q=1 := by unfold p; ring
  obtain ⟨l,Hl⟩ := eventual_shift_entropy_healthy_approximation hq hQ ρ he.1 hε
  let A : ℕ→ℝ := healthyMean (l+1) ρ
  let C : ℕ→ℝ := weightedHealthyMean (l+1) ρ
  let rhs (j : ℕ) := θ*v + p*θ*C (j+1) - q*θ*A j+2*ε
  have Hpt : ∀ᶠ j : ℕ in atTop, actualBulkEntropy 1 q ρ ≤ rhs j := by
    have HT := (actual_boundary_positive_part_tendsto hq hQ ρ he.1).comp
      (tendsto_add_atTop_nat (1+l))
    filter_upwards [Hl,HT.eventually_lt_const hε] with j hj hb
    have hb' : (∫ x,localEntropy (j+1+l+1) (j+1+l) q ρ x ∂ρ)≤ε := by
      have H0 : j+(1+l)=j+1+l := by omega
      simp only [Function.comp_apply,H0] at hb
      exact (le_max_right _ _).trans hb.le
    have Hs := actual_front_entropy_balance (j+1+l) hq hQ ρ he.1
    have HJ := shiftJ_nonneg (j+1+l) hq hQ ρ he.1
    have HC := shiftCross_nonneg (j+1+l) hq hQ ρ he.1
    have HC' := actualBulkEntropy_monotone hq hQ ρ he.1 (show 1≤j+1+l by omega)
    change 0 = -actualBulkEntropy (j+1+l) q ρ + (∫ x,localEntropy (j+1+l+1) (j+1+l) q ρ x ∂ρ) +
      (θ*v - _ - q * FA1F.entropyIncrement (actualR (j+1+l) ρ) (proposalWeight q) +
       p * FA1F.entropyIncrement (actualT (j+1+l) ρ) (proposalWeight q) - _) at Hs
    have EL := mul_le_mul_of_nonneg_left (abs_le.mp hj.1.le).1 hq.le
    have ER := mul_le_mul_of_nonneg_left (abs_le.mp hj.2.le).2 hp
    change _ ≤ θ*v+p*θ*C (j+1)-q*θ*A j+2*ε
    nlinarith only [Hs,HJ,HC,HC',hb',EL,ER,hpq,mul_comm p ε,mul_comm q ε]
  let u (j : ℕ) := actualBulkEntropy 1 q ρ
  have Hadd := frontAvg_eventually_le u rhs Hpt
  have Herr := frontAvg_discard_prefix u rhs Hpt
  have HD := actual_healthy_drift_decorrelated (l+1) hq hQ ρ he
  have Hshift := frontAvg_shift_error C 1 (weightedHealthyMean_abs ρ (l+1))
  have Hcorr : Tendsto (fun M=>p*θ*(frontAvg (fun j=>C (j+1)) M - vacancyMass ρ*frontAvg A M))
      atTop (𝓝 0) := by
    have HH := (Hshift.add HD).const_mul (p*θ)
    simp only [add_zero,mul_zero] at HH
    apply HH.congr
    intro M
    change p*θ*((frontAvg (fun j=>C (j+1)) M-frontAvg C M) +
      (frontAvg C M-vacancyMass ρ*frontAvg A M))=_
    ring
  obtain ⟨M,hM,HM,HerrM,HcorrM⟩ := (by
    filter_upwards [eventually_ge_atTop (1:ℕ),Hadd,Herr.eventually_lt_const hε,
      Hcorr.eventually_lt_const hε] with M hM HM HErr HCorr
    exact ⟨hM,HM,HErr,HCorr⟩ : ∀ᶠ M : ℕ in atTop, 1≤M ∧
      frontAvg u M≤frontAvg rhs M+frontAvg (fun j=>max 0 (u j-rhs j)) M ∧
      frontAvg (fun j=>max 0 (u j-rhs j)) M<ε ∧
      p*θ*(frontAvg (fun j=>C (j+1)) M-vacancyMass ρ*frontAvg A M)<ε).exists
  have hM' : 0<M := by omega
  have HE : frontAvg rhs M =
      θ*v+p*θ*frontAvg (fun j=>C (j+1)) M-q*θ*frontAvg A M+2*ε := by
    unfold rhs
    rw [frontAvg_add,frontAvg_sub,frontAvg_add,frontAvg_mul,frontAvg_mul,
      frontAvg_const _ hM',frontAvg_const _ hM',frontAvg_mul]
  have H0 : frontAvg u M=actualBulkEntropy 1 q ρ := frontAvg_const _ hM'
  rw [HE,H0] at HM
  have Hv : v=q-p*vacancyMass ρ := drift_vacancyMass q ρ
  have Hunit := (frontAvg_healthy_bounds M (l+1) ρ).2
  have Hsign : θ*v*(1-frontAvg A M)≤0 := by
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hθ hv) (sub_nonneg.mpr Hunit)
  have Hrewrite : θ*v+p*θ*frontAvg (fun j=>C (j+1)) M-q*θ*frontAvg A M =
      θ*v*(1-frontAvg A M)+
      p*θ*(frontAvg (fun j=>C (j+1)) M-vacancyMass ρ*frontAvg A M) := by
    rw [Hv]
    ring
  rw [Hrewrite] at HM
  dsimp [ε] at HM HerrM HcorrM
  nlinarith only [HM,HerrM,HcorrM,Hsign,hB]

#print axioms actual_extremal_stationary_drift_pos
end FA1FFront
