import NashQuenchedCovariance
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

abbrev spinMean (s : InfiniteSpin) := spatialMean ((fun _=>0),s)
abbrev spinLimit (s : InfiniteSpin) := magnetizationLimit ((fun _=>0),s)

lemma spatialMean_onlySpin (J : Disorder) (s : InfiniteSpin) (n : ℕ) :
    spatialMean (J,s) n=spinMean s n := rfl

lemma magnetizationLimit_onlySpin (J : Disorder) (s : InfiniteSpin) :
    magnetizationLimit (J,s)=spinLimit s := by
  change magnetizationLimit (J,s)=magnetizationLimit ((fun _=>0),s)
  unfold magnetizationLimit oscUpper
  simp_rw [← spatialMean_is_average]
  rfl

def positiveSpinPhase : Set InfiniteSpin :=
  {s | Tendsto (spinMean s) atTop (𝓝 (spinLimit s)) ∧ 0<spinLimit s}

def negativeSpinPhase : Set InfiniteSpin :=
  {s | Tendsto (spinMean s) atTop (𝓝 (spinLimit s)) ∧ spinLimit s<0}

lemma spinLimit_measurable : Measurable spinLimit :=
  magnetizationLimit_measurable.comp (measurable_const.prodMk measurable_id)

lemma spinMean_measurable (n : ℕ) : Measurable (fun s=>spinMean s n) :=
  (spatialMean_measurable n).comp (measurable_const.prodMk measurable_id)

lemma positiveSpinPhase_measurable : MeasurableSet positiveSpinPhase :=
  (measurableSet_tendsto_fun spinMean_measurable spinLimit_measurable).inter
    (measurableSet_lt measurable_const spinLimit_measurable)

lemma negativeSpinPhase_measurable : MeasurableSet negativeSpinPhase :=
  (measurableSet_tendsto_fun spinMean_measurable spinLimit_measurable).inter
    (measurableSet_lt spinLimit_measurable measurable_const)

lemma spinLimit_eq_of_tendsto {s : InfiniteSpin} {x : ℝ} (H : Tendsto (spinMean s) atTop (𝓝 x)) :
    spinLimit s=x := by
  unfold spinLimit magnetizationLimit oscUpper
  simp_rw [← spatialMean_is_average]
  exact H.limsup_eq

lemma spinMean_change_small (A : Finset ℤ) {x y : InfiniteSpin}
    (h : ∀ i∉A,x i=y i) :
    Tendsto (fun n=>spinMean x n-spinMean y n) atTop (𝓝 0) := by
  have H (n : ℕ) : |spinMean x n-spinMean y n|≤2*(A.card:ℝ)*(n:ℝ)⁻¹ := by
    unfold spinMean spatialMean
    rw [← mul_sub, ← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)⁻¹)]
    let S := (Finset.range n).filter fun (i : ℕ)=>(i:ℤ)∈A
    have E : ∑ i ∈ Finset.range n, (sign (x (i:ℤ))-sign (y (i:ℤ))) =
        ∑ i ∈ S,(sign (x (i:ℤ))-sign (y (i:ℤ))) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : (i:ℤ)∈A <;> simp [hi,h _]
    rw [E]
    have hc : S.card≤A.card := by
      have Hsub : (S.image ((↑):ℕ→ℤ))⊆A := by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_filter.mp hj).2
      have C := Finset.card_le_card Hsub
      rwa [Finset.card_image_of_injective S Nat.cast_injective] at C
    have b (i : ℕ) : |sign (x (i:ℤ))-sign (y (i:ℤ))|≤2 := by
      exact (abs_sub _ _).trans (by rw [sign_abs,sign_abs]; norm_num)
    have K := (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (s:=S) (fun i _=>b i))
    rw [Finset.sum_const,nsmul_eq_mul] at K
    have K' := K.trans (mul_le_mul_of_nonneg_right (show (S.card:ℝ)≤A.card by exact_mod_cast hc) (by norm_num))
    exact (mul_le_mul_of_nonneg_left K' (by positivity)).trans_eq (by ring)
  apply squeeze_zero_norm (fun n=>by simpa only [Real.norm_eq_abs] using H n)
  simpa using tendsto_inverse_atTop_nhds_zero_nat.const_mul (2*(A.card:ℝ))

lemma positive_phase_finite_changes (A : Finset ℤ) {x y : InfiniteSpin}
    (h : ∀ i∉A,x i=y i) : x∈positiveSpinPhase ↔ y∈positiveSpinPhase := by
  have EX : Tendsto (fun n=>spinMean y n-spinMean x n) atTop (𝓝 0) :=
    spinMean_change_small A fun i hi=>(h i hi).symm
  have EY := spinMean_change_small A h
  constructor
  · intro H
    have K := EX.add H.1
    have T : Tendsto (spinMean y) atTop (𝓝 (spinLimit x)) := by
      simpa only [sub_add_cancel,zero_add] using K
    rw [← spinLimit_eq_of_tendsto T] at T
    exact ⟨T,(spinLimit_eq_of_tendsto (by simpa only [sub_add_cancel,zero_add] using K)).symm ▸ H.2⟩
  · intro H
    have K := EY.add H.1
    have T : Tendsto (spinMean x) atTop (𝓝 (spinLimit y)) := by
      simpa only [sub_add_cancel,zero_add] using K
    have E := spinLimit_eq_of_tendsto T
    exact ⟨E.symm ▸ T,E.symm ▸ H.2⟩

lemma negative_phase_finite_changes (A : Finset ℤ) {x y : InfiniteSpin}
    (h : ∀ i∉A,x i=y i) : x∈negativeSpinPhase ↔ y∈negativeSpinPhase := by
  constructor
  · intro H
    have K := (spinMean_change_small A fun i hi=>(h i hi).symm).add H.1
    have T : Tendsto (spinMean y) atTop (𝓝 (spinLimit x)) := by
      simpa only [sub_add_cancel,zero_add] using K
    have E := spinLimit_eq_of_tendsto T
    exact ⟨E.symm ▸ T,E.symm ▸ H.2⟩
  · intro H
    have K := (spinMean_change_small A h).add H.1
    have T : Tendsto (spinMean x) atTop (𝓝 (spinLimit y)) := by
      simpa only [sub_add_cancel,zero_add] using K
    have E := spinLimit_eq_of_tendsto T
    exact ⟨E.symm ▸ T,E.symm ▸ H.2⟩

end NishimoriCoexistence
