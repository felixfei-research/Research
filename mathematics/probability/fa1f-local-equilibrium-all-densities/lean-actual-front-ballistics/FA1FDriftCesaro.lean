import FA1FDriftZeroBulk
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

def frontAvg (f : ℕ→ℝ) (M : ℕ) : ℝ := (M:ℝ)⁻¹ * ∑ j ∈ Finset.range M,f j

lemma frontAvg_mono (f g : ℕ→ℝ) (H : ∀ j,f j≤g j) (M : ℕ) :
    frontAvg f M≤frontAvg g M :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>H i)) (inv_nonneg.mpr (Nat.cast_nonneg M))

lemma frontAvg_add (f g : ℕ→ℝ) (M : ℕ) :
    frontAvg (fun i=>f i+g i) M=frontAvg f M+frontAvg g M := by
  unfold frontAvg
  rw [Finset.sum_add_distrib,mul_add]

lemma frontAvg_sub (f g : ℕ→ℝ) (M : ℕ) :
    frontAvg (fun i=>f i-g i) M=frontAvg f M-frontAvg g M := by
  unfold frontAvg
  rw [Finset.sum_sub_distrib,mul_sub]

lemma frontAvg_mul (c : ℝ) (f : ℕ→ℝ) (M : ℕ) :
    frontAvg (fun i=>c*f i) M=c*frontAvg f M := by
  unfold frontAvg
  rw [← Finset.mul_sum]
  ring

lemma frontAvg_const (c : ℝ) {M : ℕ} (hM : 0<M) : frontAvg (fun _=>c) M=c := by
  unfold frontAvg
  have H : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp [Finset.sum_const,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ H]

lemma frontAvg_shift_error (f : ℕ→ℝ) (C : ℝ) (h : ∀ i, |f i|≤C) :
    Tendsto (fun M=>frontAvg (fun i=>f (i+1)) M-frontAvg f M) atTop (𝓝 0) := by
  have E (M : ℕ) : frontAvg (fun i=>f (i+1)) M-frontAvg f M=(M:ℝ)⁻¹*(f M-f 0) := by
    have H₁ := Finset.sum_range_succ f M
    have H₂ := Finset.sum_range_succ' f M
    unfold frontAvg
    rw [← mul_sub]
    congr 1
    linarith only [H₁,H₂]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have Habs (M : ℕ) : |(M:ℝ)|=(M:ℝ) := abs_of_nonneg (Nat.cast_nonneg M)
  simp only [sub_zero,Real.norm_eq_abs,E,abs_mul,abs_inv,Habs]
  have HC : Tendsto (fun M : ℕ=>(M:ℝ)⁻¹*(C+C)) atTop (𝓝 0) := by
    simpa using tendsto_inverse_atTop_nhds_zero_nat.mul_const (C+C)
  exact squeeze_zero (fun _=>mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (abs_nonneg _))
    (fun M=>mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (h _) (h _)))
      (inv_nonneg.mpr (Nat.cast_nonneg _))) HC

/-- A finite initial segment does not affect the upper Cesàro comparison. -/
lemma frontAvg_eventually_le (f g : ℕ→ℝ) (h : ∀ᶠ j in atTop, f j≤g j) :
    ∀ᶠ M in atTop, frontAvg f M≤frontAvg g M+frontAvg (fun j=>max 0 (f j-g j)) M := by
  apply Eventually.of_forall
  intro M
  rw [← frontAvg_add]
  apply frontAvg_mono
  intro j
  linarith [le_max_right 0 (f j-g j)]

lemma frontAvg_discard_prefix (f g : ℕ→ℝ) (h : ∀ᶠ j in atTop, f j≤g j) :
    Tendsto (frontAvg (fun j=>max 0 (f j-g j))) atTop (𝓝 0) := by
  have H : Tendsto (fun j=>max 0 (f j-g j)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with j hj
    exact (max_eq_left (sub_nonpos.mpr hj)).symm
  exact H.cesaro

def frontVacancy (x : State) : ℝ := if x 0 then 1 else 0

def vacancyObs : FrontContinuumObs :=
  BoundedContinuousFunction.mkOfCompact ⟨frontVacancy,continuous_of_prefixObservable (m:=1)
    (by intro x y h; unfold frontVacancy; rw [h 0 (by omega)])⟩

def vacancyMass (ρ : Measure State) : ℝ := ∫ x,frontVacancy x ∂ρ

lemma drift_vacancyMass (q : ℝ) (ρ : Measure State) [IsProbabilityMeasure ρ] :
    invariantDrift q ρ=q-(1-q)*vacancyMass ρ := by
  unfold invariantDrift vacancyMass frontDrift
  have H : Integrable (fun x => (1-q)*frontVacancy x) ρ := (vacancyObs.integrable ρ).const_mul _
  change (∫ x,q-(1-q)*frontVacancy x ∂ρ)=_
  rw [integral_sub (integrable_const _) H,integral_const_mul]
  simp

def healthyMean (l : ℕ) (ρ : Measure State) (j : ℕ) : ℝ :=
  ∫ x,healthyAfter (j+1) l x ∂ρ

def weightedHealthyMean (l : ℕ) (ρ : Measure State) (j : ℕ) : ℝ :=
  ∫ x,frontVacancy x*healthyAfter (j+1) l x ∂ρ

lemma frontAvg_healthy_integral (M l : ℕ) (ρ : Measure State) [IsProbabilityMeasure ρ]
    (g : FrontContinuumObs) :
    frontAvg (fun j => ∫ x,g x*healthyAfter (j+1) l x ∂ρ) M =
      ∫ x,g x*healthyMarkerObs M l x ∂ρ := by
  unfold frontAvg
  have E (x : State) : g x*healthyMarkerObs M l x =
      (M:ℝ)⁻¹ * ∑ j ∈ Finset.range M,g x*healthyAfter (j+1) l x := by
    change g x*((∑ j ∈ Finset.range M,healthyAfter (j+1) l x)/M)=_
    rw [←Finset.mul_sum]
    ring
  simp_rw [E,integral_const_mul]
  have HI (j : ℕ) : Integrable (fun x=>g x*healthyAfter (j+1) l x) ρ := by
    let b := BoundedContinuousFunction.mkOfCompact
      ⟨healthyAfter (j+1) l,continuous_of_prefixObservable (healthyAfter_prefix (j+1) l)⟩
    exact (g*b).integrable ρ
  rw [integral_finset_sum _ (fun j _=>HI j)]

lemma frontAvg_healthy_bounds (M l : ℕ) (ρ : Measure State) [IsProbabilityMeasure ρ] :
    0≤frontAvg (healthyMean l ρ) M ∧ frontAvg (healthyMean l ρ) M≤1 := by
  have Hb (x : State) : 0≤healthyMarkerObs M l x := by
    change 0≤healthyMarkerSum M l x/M
    exact div_nonneg (Finset.sum_nonneg (fun j _=>(healthyAfter_bounded _ _ x).1)) (Nat.cast_nonneg _)
  have E : frontAvg (healthyMean l ρ) M=∫ x,healthyMarkerObs M l x ∂ρ := by
    simpa only [healthyMean,BoundedContinuousFunction.coe_one,Pi.one_apply,one_mul] using
      frontAvg_healthy_integral M l ρ (1:FrontContinuumObs)
  rw [E]
  refine ⟨integral_nonneg Hb,?_⟩
  simpa using integral_mono ((healthyMarkerObs M l).integrable ρ) (integrable_const (1:ℝ))
    (fun x=>(abs_le.mp (healthyMarkerObs_bounded M l x)).2)

theorem actual_healthy_drift_decorrelated (l : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (he : ExtremalStationaryFront q ρ) :
    Tendsto (fun M => frontAvg (weightedHealthyMean l ρ) M -
      vacancyMass ρ*frontAvg (healthyMean l ρ) M) atTop (𝓝 0) := by
  have H := actual_extremal_healthy_marker_decorrelation l hq hQ ρ he vacancyObs
  have E (M : ℕ) : frontAvg (healthyMean l ρ) M=∫ x,healthyMarkerObs M l x ∂ρ := by
    simpa only [healthyMean,BoundedContinuousFunction.coe_one,Pi.one_apply,one_mul] using
      frontAvg_healthy_integral M l ρ (1:FrontContinuumObs)
  apply H.congr
  intro M
  have Hm := frontAvg_healthy_integral M l ρ vacancyObs
  change frontAvg (weightedHealthyMean l ρ) M =
    (∫ x,frontVacancy x*healthyMarkerObs M l x ∂ρ) at Hm
  rw [Hm,E]
  change (∫ x,healthyMarkerObs M l x*frontVacancy x ∂ρ)-_ =
    (∫ x,frontVacancy x*healthyMarkerObs M l x ∂ρ)-_
  unfold vacancyMass
  rw [mul_comm (∫ x,healthyMarkerObs M l x ∂ρ)]
  simp_rw [mul_comm (healthyMarkerObs M l _)]
  rfl

#print axioms actual_healthy_drift_decorrelated
end FA1FFront
