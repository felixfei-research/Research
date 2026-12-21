import SteklovStripNegativeCount

/-!
The true flat Dirichlet-end, Dirichlet-bottom collar test spaces
used in the manuscript's nondegenerate-limit argument. The bottom
trace vanishes by exact even/odd cancellation; this is not the count
for the two physical sides in the thin regime. The top boundary
measure and actual planar gradient are the same as in stripForm.
-/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace SharpSteklov

private def pairedIndex {ι : Type*} (J : ι → ℕ) (i : ι × Bool) : StripModeIndex := (J i.1,i.2)

private theorem pairedIndex_injective {ι : Type*} {J : ι → ℕ} (hJ : Function.Injective J) :
    Function.Injective (pairedIndex J) := by
  intro i j h
  have h1 : J i.1=J j.1 := congrArg (fun v : StripModeIndex => v.1) h
  have h2 : i.2=j.2 := congrArg (fun v : StripModeIndex => v.2) h
  exact Prod.ext (hJ h1) h2

private def collarPairCoefficients {ι : Type*} :
    (ι → ℝ) →ₗ[ℝ] (ι × Bool → ℝ) where
  toFun c i := c i.1/2
  map_add' := by
    intro u v
    funext i
    change (u i.1+v i.1)/2 = u i.1/2+v i.1/2
    ring
  map_smul' := by
    intro k u
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

private def collarSynthesis {ι : Type*} [Fintype ι] (L h : ℝ) (J : ι → ℕ) :
    (ι → ℝ) →ₗ[ℝ] PlanarTest :=
  (synthStripLinear L h (pairedIndex J)).comp collarPairCoefficients

private theorem collarSynthesis_read {ι : Type*} [Fintype ι] (L h : ℝ)
    (J : ι → ℕ) (c : ι → ℝ) :
    collarSynthesis L h J c = synthStrip L h (pairedIndex J) (fun i => c i.1/2) := rfl

private theorem collarSynthesis_bottom {ι : Type*} [Fintype ι] {L h : ℝ}
    (hL : 0 < L) (hh : 0 < h) (J : ι → ℕ) (c : ι → ℝ) (x : ℝ) :
    collarSynthesis L h J c x (-h) = 0 := by
  rw [collarSynthesis_read]
  unfold synthStrip
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  rw [Fintype.sum_bool]
  have hf : paritySign false = 1 := rfl
  have ht : paritySign true = -1 := rfl
  simp only [pairedIndex,stripMode,stripVertical_bottom (longfreq_positive hL (J i)) hh,
    hf,ht,mul_one]
  ring

private theorem paired_branch_le_q_add_bottom_cost {L h : ℝ}
    (hL : 0 < L) (hh : 0 < h) (n : ℕ) :
    (stripModeEigen L h (n,false)+stripModeEigen L h (n,true))/2 ≤ longfreq L n + 1/(2*h) := by
  let q := longfreq L n
  have hq : 0 < q := longfreq_positive hL n
  have he : stripModeEigen L h (n,false) ≤ q := by
    apply (mul_le_mul_iff_left₀ hh).mp
    rw [even_mode_scaled]
    change (q*h)*evenRatio (q*h) ≤ q*h
    have hc : Real.sinh (q*h) < Real.cosh (q*h) := by
      rw [Real.sinh_eq,Real.cosh_eq]
      linarith [Real.exp_pos (-(q*h))]
    have hr : evenRatio (q*h) ≤ 1 := (div_le_iff₀ (Real.cosh_pos _)).2 (by
      simpa only [one_mul] using hc.le)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr (mul_nonneg hq.le hh.le)
  have ho : stripModeEigen L h (n,true) ≤ q+1/h := by
    apply (mul_le_mul_iff_left₀ hh).mp
    rw [odd_mode_scaled]
    calc
      _ ≤ q*h+1 := oddDisp_le_self_add_one (mul_pos hq hh)
      _ = _ := by rw [add_mul,div_mul_cancel₀ _ hh.ne']
  have hc : (1 : ℝ)/h=2*(1/(2*h)) := by field_simp [hh.ne'] <;> ring
  rw [hc] at ho
  linarith only [he,ho]

private theorem collarSynthesis_true_form_diagonal {ι : Type*} [Fintype ι] {L h : ℝ}
    (hL : 0 < L) (hh : 0 < h) (t : ℝ) (J : ι → ℕ) (hJ : Function.Injective J)
    (c : ι → ℝ) :
    stripForm L h t (collarSynthesis L h J c) =
      ∑ i, (((stripModeEigen L h (J i,false)+stripModeEigen L h (J i,true))/2)-t)*
        (L/2*(c i)^2) := by
  rw [collarSynthesis_read,strip_form_synth_diagonal hL hh t (pairedIndex J)
    (pairedIndex_injective hJ),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [pairedIndex]
  ring

private theorem collarSynthesis_negative {ι : Type*} [Fintype ι] {L h t : ℝ}
    (hL : 0 < L) (hh : 0 < h) (J : ι → ℕ) (hJ : Function.Injective J)
    (hQ : ∀ i, longfreq L (J i)+1/(2*h) < t) {c : ι → ℝ} (hc : c ≠ 0) :
    stripForm L h t (collarSynthesis L h J c) < 0 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra hn
    apply hc
    funext i
    by_contra hi
    exact hn ⟨i,hi⟩
  have hLow (i : ι) :
      (stripModeEigen L h (J i,false)+stripModeEigen L h (J i,true))/2-t < 0 :=
    sub_neg.mpr ((paired_branch_le_q_add_bottom_cost hL hh (J i)).trans_lt (hQ i))
  rw [collarSynthesis_true_form_diagonal hL hh t J hJ]
  calc
    _ < ∑ _i : ι, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact mul_nonpos_of_nonpos_of_nonneg (hLow i).le (mul_nonneg (by positivity) (sq_nonneg _))
      · exact ⟨j,Finset.mem_univ j,mul_neg_of_neg_of_pos (hLow j)
          (mul_pos (by positivity) (sq_pos_of_ne_zero hj))⟩
    _ = _ := by simp

/-- Flat, one-physical-side lower count with zero data on all three
artificial cut edges, on the real smooth strip. -/
theorem actual_one_sided_D_collar_count {L h t : ℝ} (hL : 0 < L) (hh : 0 < h) :
    ∃ W : Submodule ℝ PlanarTest, FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = strictPositiveIndexCount (L*(t-1/(2*h))/Real.pi) ∧
      L*(t-1/(2*h))/Real.pi-1 ≤ (Module.finrank ℝ W : ℝ) ∧
      (∀ u ∈ W, ContDiff ℝ ⊤ (fun z : ℝ × ℝ => u z.1 z.2) ∧
        (∀ y, u 0 y=0 ∧ u L y=0) ∧ (∀ x, u x (-h)=0)) ∧
      (∀ u ∈ W, u ≠ 0 → stripForm L h t u < 0) ∧
      (∀ u ∈ W, u ≠ 0 → ∃ x ∈ Icc 0 L, u x h ≠ 0) := by
  let N := strictPositiveIndexCount (L*(t-1/(2*h))/Real.pi)
  let J (i : Fin N) := i.val
  have hJ : Function.Injective J := fun i j h => Fin.ext h
  have hQ (i : Fin N) : longfreq L (J i)+1/(2*h) < t := by
    have hc := strictPositiveIndexCount_lt i
    have hh := (lt_div_iff₀ Real.pi_pos).mp hc
    have hB : longfreq L (J i) < t-1/(2*h) := by
      apply (div_lt_iff₀ hL).2
      simpa only [mul_comm (t-1/(2*h)) L] using hh
    linarith only [hB]
  let F := collarSynthesis L h J
  have hInj : Function.Injective F := by
    intro c d hEq
    by_contra hn
    have hz : F (c-d)=0 := by rw [map_sub,hEq,sub_self]
    have hNeg := collarSynthesis_negative hL hh J hJ hQ (sub_ne_zero.mpr hn)
    change stripForm L h t (F (c-d)) < 0 at hNeg
    rw [hz,stripForm_zero] at hNeg
    exact (lt_irrefl 0) hNeg
  have hR : Module.finrank ℝ (LinearMap.range F)=N := by
    rw [LinearMap.finrank_range_of_inj hInj,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  refine ⟨LinearMap.range F,inferInstance,hR,?_,?_,?_,?_⟩
  · rw [hR]
    exact strictPositiveIndexCount_lower _
  · rintro u ⟨c,rfl⟩
    refine ⟨?_,?_,collarSynthesis_bottom hL hh J c⟩
    · change ContDiff ℝ ⊤ (fun z : ℝ × ℝ => collarSynthesis L h J c z.1 z.2)
      rw [collarSynthesis_read]
      exact smooth_synthStrip L h (pairedIndex J) (fun i => c i.1/2)
    · change ∀ y : ℝ, collarSynthesis L h J c 0 y = 0 ∧ collarSynthesis L h J c L y = 0
      rw [collarSynthesis_read]
      exact synthStrip_dirichlet hL h (pairedIndex J) (fun i => c i.1/2)
  · rintro u ⟨c,rfl⟩ hu
    have hc : c ≠ 0 := fun e => hu (by rw [e,map_zero])
    exact collarSynthesis_negative hL hh J hJ hQ hc
  · rintro u ⟨c,rfl⟩ hu
    have hc : c ≠ 0 := fun e => hu (by rw [e,map_zero])
    have hPaired : (fun i : Fin N × Bool => c i.1/2) ≠ 0 := by
      intro e
      apply hc
      funext i
      have H := congrFun e (i,false)
      change c i/2=0 at H
      change c i=0
      linarith only [H]
    obtain ⟨x,hx,hFace⟩ := synthStrip_trace_separates_actual_rectangle hL hh
      (pairedIndex J) (pairedIndex_injective hJ) (fun i => c i.1/2) hPaired
    rw [← collarSynthesis_read L h J c] at hFace
    change F c x h ≠ 0 ∨ F c x (-h) ≠ 0 at hFace
    exact ⟨x,hx,hFace.resolve_right (not_not_intro (collarSynthesis_bottom hL hh J c x))⟩

#print axioms actual_one_sided_D_collar_count
end SharpSteklov
