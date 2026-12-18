import GinibreBulkCutoffSides

open MeasureTheory Filter Set
open scoped ENNReal Topology Real InnerProductSpace

namespace GinibreWall
noncomputable section

lemma bulkLimR_meas (y₀ : ℝ) : Measurable (bulkLimR y₀) := by
  unfold bulkLimR bulkEnergy
  fun_prop

lemma bulkLimR_level_finite (y₀ c : ℝ) (hc : 0 < c) :
    {p : ℝ | bulkLimR y₀ p = c}.Finite := by
  by_cases h : Set.Nonempty {p : ℝ | bulkLimR y₀ p = c}
  · obtain ⟨q,hq⟩ := h
    refine ((Set.finite_singleton (-q)).insert q).subset ?_
    intro p hp
    have hEq : bulkLimR y₀ p = bulkLimR y₀ q := hp.trans hq.symm
    unfold bulkLimR at hEq
    have hEs := congrArg (fun a : ℝ => a⁻¹) hEq
    simp only [inv_inv] at hEs
    unfold bulkEnergy at hEs
    have h4 : (2*π)^2 ≠ 0 := pow_ne_zero _ (by positivity)
    have hfac : (2*π)^2*(p^2-q^2)=0 := by linear_combination hEs
    have hsq := (mul_eq_zero.mp hfac).resolve_left h4
    have hdis : (p-q)*(p+q)=0 := by linear_combination hsq
    rcases mul_eq_zero.mp hdis with h1|h2
    · have : p=q := by linarith
      simp [this]
    · have : p= -q := by linarith
      simp [this]
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact Set.finite_empty

lemma bulkLimR_ae_ne (y₀ c : ℝ) (hc : 0 < c) :
    ∀ᵐ p ∂(volume : Measure ℝ), bulkLimR y₀ p ≠ c := by
  rw [ae_iff]
  simpa using (bulkLimR_level_finite y₀ c hc).measure_zero (volume : Measure ℝ)

def bulkFreqCut (S : Set ℝ) (hS : MeasurableSet S) : BulkL2 →L[ℂ] BulkL2 :=
  let F := bulkFourierL2Unitary
  F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((bulkLpMul (S.indicator (fun _ => (1:ℂ))) (measurable_const.indicator hS)
      (fun p => by by_cases hp : p ∈ S <;> simp [hp])).comp F.toContinuousLinearEquiv.toContinuousLinearMap)

lemma bulkFreqCut_ae (S : Set ℝ) (hS : MeasurableSet S) (f : BulkL2) :
    bulkFourierL2Unitary (bulkFreqCut S hS f) =ᵐ[volume]
      fun p => S.indicator (fun _ => (1:ℂ)) p * bulkFourierL2Unitary f p := by
  let F := bulkFourierL2Unitary
  change F (F.symm _) =ᵐ[volume] _
  rw [F.apply_symm_apply]
  exact bulkLpMulLM_ae _ (measurable_const.indicator hS) (fun p => by by_cases hp : p ∈ S <;> simp [hp]) _

def bulkFreqHi (y₀ c δ : ℝ) := {p : ℝ | c+δ ≤ bulkLimR y₀ p}
def bulkFreqLo (y₀ c δ : ℝ) := {p : ℝ | bulkLimR y₀ p ≤ c-δ}

lemma bulkFreqHi_meas (y₀ c δ : ℝ) : MeasurableSet (bulkFreqHi y₀ c δ) :=
  measurableSet_le measurable_const (bulkLimR_meas y₀)
lemma bulkFreqLo_meas (y₀ c δ : ℝ) : MeasurableSet (bulkFreqLo y₀ c δ) :=
  measurableSet_le (bulkLimR_meas y₀) measurable_const

def bulkFreqSeparate (y₀ c δ : ℝ) (f : BulkL2) :=
  bulkFreqCut (bulkFreqHi y₀ c δ) (bulkFreqHi_meas y₀ c δ) f +
    bulkFreqCut (bulkFreqLo y₀ c δ) (bulkFreqLo_meas y₀ c δ) f

lemma bulkDefLimitCutoff_high_freq (y₀ c δ : ℝ) (hδ : 0 < δ) (f : BulkL2) :
    let g := bulkFreqCut (bulkFreqHi y₀ c δ) (bulkFreqHi_meas y₀ c δ) f
    bulkDefLimitCutoff y₀ c g = g := by
  intro g
  apply bulkFourierL2Unitary.injective
  apply Lp.ext
  filter_upwards [bulkDefLimitCutoff_ae y₀ c g, bulkFreqCut_ae _ (bulkFreqHi_meas y₀ c δ) f] with p hp hg
  rw [hp]
  change bulkFourierL2Unitary g p = _ at hg
  rw [hg]
  by_cases hh : p ∈ bulkFreqHi y₀ c δ
  · have hl : c < bulkLimR y₀ p := by linarith [show c+δ ≤ bulkLimR y₀ p from hh]
    simp [hh,bulkThresholdFn,hl]
  · simp [hh]

lemma bulkDefLimitCutoff_low_freq (y₀ c δ : ℝ) (hδ : 0 < δ) (f : BulkL2) :
    let g := bulkFreqCut (bulkFreqLo y₀ c δ) (bulkFreqLo_meas y₀ c δ) f
    bulkDefLimitCutoff y₀ c g = 0 := by
  intro g
  apply bulkFourierL2Unitary.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [bulkDefLimitCutoff_ae y₀ c g, bulkFreqCut_ae _ (bulkFreqLo_meas y₀ c δ) f,
    Lp.coeFn_zero ℂ 2 volume] with p hp hg hz
  rw [hp,hz]
  change bulkFourierL2Unitary g p = _ at hg
  rw [hg]
  by_cases hh : p ∈ bulkFreqLo y₀ c δ
  · have hl : ¬c < bulkLimR y₀ p := by linarith [show bulkLimR y₀ p ≤ c-δ from hh]
    simp [hh,bulkThresholdFn,hl]
  · simp [hh]

lemma bulkFreqSeparate_tendsto (y₀ c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ)
    (f : BulkL2) :
    Tendsto (fun n : ℕ => bulkFreqSeparate y₀ c (δ/((n:ℝ)+1)) f) atTop (𝓝 f) := by
  let F := bulkFourierL2Unitary
  let δn := fun n : ℕ => δ / ((n : ℝ)+1)
  let V := fun n : ℕ => bulkFreqSeparate y₀ c (δn n) f
  let G := fun n : ℕ => bulkFreqHi y₀ c (δn n) ∪ bulkFreqLo y₀ c (δn n)
  have hG (n : ℕ) : MeasurableSet (G n) :=
    (bulkFreqHi_meas _ _ _).union (bulkFreqLo_meas _ _ _)
  have hV (n : ℕ) : F (V n - f) =ᵐ[volume] fun p =>
      (G n)ᶜ.indicator (fun p => -F f p) p := by
    unfold V bulkFreqSeparate
    simp only [map_sub,map_add]
    filter_upwards [Lp.coeFn_sub (F (bulkFreqCut (bulkFreqHi y₀ c (δn n)) _ f) +
        F (bulkFreqCut (bulkFreqLo y₀ c (δn n)) _ f)) (F f),
      Lp.coeFn_add (F (bulkFreqCut (bulkFreqHi y₀ c (δn n)) _ f))
        (F (bulkFreqCut (bulkFreqLo y₀ c (δn n)) _ f)),
      bulkFreqCut_ae _ (bulkFreqHi_meas y₀ c (δn n)) f,
      bulkFreqCut_ae _ (bulkFreqLo_meas y₀ c (δn n)) f] with p h₁ h₂ h₃ h₄
    rw [h₁,Pi.sub_apply,h₂,Pi.add_apply]
    change F _ p = _ at h₃ h₄
    rw [h₃,h₄]
    by_cases hA : p ∈ bulkFreqHi y₀ c (δn n)
    · have hn : 0 < δn n := by unfold δn; positivity
      have hB : p ∉ bulkFreqLo y₀ c (δn n) := by
        intro hB
        have hA' : c+δn n ≤ bulkLimR y₀ p := hA
        have hB' : bulkLimR y₀ p ≤ c-δn n := hB
        linarith
      simp [G,hA,hB,F]
    · by_cases hB : p ∈ bulkFreqLo y₀ c (δn n) <;> simp [G,hA,hB,F]
  have hD : Tendsto δn atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [δn,div_eq_mul_inv] using hi.const_mul δ
  have hSq (g : BulkL2) : ‖g‖^2 = ∫ p : ℝ, ‖g p‖^2 := by
    change ‖g‖^2 = _
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    have hi := L2.integrable_inner (𝕜 := ℂ) g g
    rw [← integral_re hi]
    apply integral_congr_ae
    filter_upwards [] with p
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (g p)).symm
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp (F f)).aestronglyMeasurable).1 (Lp.memLp (F f))
  have hInt : Tendsto (fun n : ℕ => ∫ p : ℝ, (G n)ᶜ.indicator (fun p => ‖F f p‖^2) p)
      atTop (𝓝 0) := by
    have hlim : ∀ᵐ p ∂(volume : Measure ℝ), Tendsto
        (fun n : ℕ => (G n)ᶜ.indicator (fun p => ‖F f p‖^2) p) atTop (𝓝 0) := by
      filter_upwards [bulkLimR_ae_ne y₀ c hc] with p hp
      apply tendsto_const_nhds.congr'
      have hgap : 0 < |bulkLimR y₀ p - c| := abs_pos.mpr (sub_ne_zero.mpr hp)
      filter_upwards [(tendsto_order.1 hD).2 _ hgap] with n hn
      have hx : p ∈ G n := by
        rcases le_total (bulkLimR y₀ p) c with h | h
        · right
          change bulkLimR y₀ p ≤ c - δn n
          rw [abs_of_nonpos (sub_nonpos.mpr h)] at hn
          linarith
        · left
          change c + δn n ≤ bulkLimR y₀ p
          rw [abs_of_nonneg (sub_nonneg.mpr h)] at hn
          linarith
      simp [hx]
    have hd := tendsto_integral_of_dominated_convergence (fun p => ‖F f p‖^2)
      (fun n => (hi.indicator (hG n).compl).aestronglyMeasurable) hi (fun n => by
        filter_upwards [] with p
        by_cases hp : p ∈ G n <;> simp [hp, sq_nonneg]) hlim
    simpa using hd
  have he (n : ℕ) : ‖V n - f‖^2 = ∫ p : ℝ, (G n)ᶜ.indicator (fun p => ‖F f p‖^2) p := by
    rw [← F.norm_map (V n-f),hSq]
    apply integral_congr_ae
    filter_upwards [hV n] with p hp
    rw [hp]
    by_cases hx : p ∈ G n <;> simp [hx]
  have hnorm : Tendsto (fun n => ‖V n-f‖) atTop (𝓝 0) := by
    have hh' := (Real.continuous_sqrt.tendsto 0).comp hInt
    convert hh' using 1
    · funext n
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt (he n))
    · simp
  exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm

theorem bulk_actual_strong_projection_limit (y₀ c : ℝ) (hc : 0 < c) (hc' : c < 1) (f : BulkL2) :
    Tendsto (fun n => bulkPN n y₀ c f) atTop (𝓝 (bulkDefLimitCutoff y₀ c f)) := by
  let S := {g : BulkL2 | ∃ δ : ℝ, 0 < δ ∧ δ ≤ c ∧ δ ≤ 1-c ∧
    ∃ f : BulkL2, bulkFreqSeparate y₀ c δ f = g}
  have hS : Dense S := by
    intro x
    let δ := min c (1-c)
    have hδ : 0 < δ := lt_min hc (by linarith)
    apply mem_closure_of_tendsto (bulkFreqSeparate_tendsto y₀ c δ hc hδ x)
    filter_upwards [] with n
    have hdle : δ / ((n:ℝ)+1) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show 0 ≤ (n:ℝ) by positivity, hδ.le]
    exact ⟨δ/((n:ℝ)+1), by positivity, hdle.trans (min_le_left _ _),
      hdle.trans (min_le_right _ _), x, rfl⟩
  refine bulk_strong_of_dense_contractions (fun n => bulkPN n y₀ c) (bulkDefLimitCutoff y₀ c)
    (fun n => bulkDefFiniteCutoff_contracts _ _ _ _) (bulkDefLimitCutoff_contracts _ _) S hS ?_ f
  rintro g ⟨δ,hδ,hd1,hd2,x,rfl⟩
  let hi := bulkFreqCut (bulkFreqHi y₀ c δ) (bulkFreqHi_meas y₀ c δ) x
  let lo := bulkFreqCut (bulkFreqLo y₀ c δ) (bulkFreqLo_meas y₀ c δ) x
  have h1 : ∀ᵐ p ∂(volume : Measure ℝ), bulkFourierL2Unitary hi p ≠ 0 → c+δ ≤ bulkLimR y₀ p := by
    filter_upwards [bulkFreqCut_ae _ (bulkFreqHi_meas y₀ c δ) x] with p hp hne
    by_contra h
    have hnot : p ∉ bulkFreqHi y₀ c δ := h
    exact hne (hp.trans (by simp [hnot]))
  have h2 : ∀ᵐ p ∂(volume : Measure ℝ), bulkFourierL2Unitary lo p ≠ 0 → bulkLimR y₀ p ≤ c-δ := by
    filter_upwards [bulkFreqCut_ae _ (bulkFreqLo_meas y₀ c δ) x] with p hp hne
    by_contra h
    have hnot : p ∉ bulkFreqLo y₀ c δ := h
    exact hne (hp.trans (by simp [hnot]))
  have hhi := bulkCutoff_high_support y₀ c δ hc' hδ hd2 hi h1
  have hlo := bulkCutoff_low_support y₀ c δ hc hδ hd1 lo h2
  have hh : Tendsto (fun n => bulkPN n y₀ c hi) atTop (𝓝 hi) := by
    simpa [ContinuousLinearMap.sub_apply,bulkOne] using (tendsto_const_nhds (x := hi)).sub hhi
  change Tendsto (fun n => bulkPN n y₀ c (hi+lo)) atTop
    (𝓝 (bulkDefLimitCutoff y₀ c (hi+lo)))
  simp_rw [map_add]
  rw [bulkDefLimitCutoff_high_freq y₀ c δ hδ x, bulkDefLimitCutoff_low_freq y₀ c δ hδ x, add_zero]
  simpa using hh.add hlo

#print axioms bulk_actual_strong_projection_limit

end
end GinibreWall
