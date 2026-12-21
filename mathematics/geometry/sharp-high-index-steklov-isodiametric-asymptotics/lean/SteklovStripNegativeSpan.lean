import SteklovStripModes
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Actual smooth Dirichlet-end negative subspaces on the continuous rectangle.
Every vector is an explicitly synthesized finite sum of genuine scalar
modes, with actual pointwise traces and actual bulk gradient energy.
-/
noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators

namespace SharpSteklov
variable {ι : Type*} [Fintype ι]

def synthStrip (L h : ℝ) (J : ι → StripModeIndex) (c : ι → ℝ) : PlanarTest :=
  fun x y => ∑ i, c i * stripMode L h (J i) x y

def synthStripLinear (L h : ℝ) (J : ι → StripModeIndex) : (ι → ℝ) →ₗ[ℝ] PlanarTest where
  toFun := synthStrip L h J
  map_add' c d := by
    funext x y
    simp [synthStrip,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' k c := by
    funext x y
    simp [synthStrip,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem smooth_synthStrip (L h : ℝ) (J : ι → StripModeIndex) (c : ι → ℝ) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ => synthStrip L h J c z.1 z.2) := by
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (smooth_stripMode L h (J i))

theorem synthStrip_dirichlet {L : ℝ} (hL : 0 < L) (h : ℝ)
    (J : ι → StripModeIndex) (c : ι → ℝ) (y : ℝ) :
    synthStrip L h J c 0 y = 0 ∧ synthStrip L h J c L y = 0 := by
  simp [synthStrip,stripMode_left,stripMode_right hL]

theorem deriv_synthStrip_x (L h : ℝ) (J : ι → StripModeIndex) (c : ι → ℝ) (x y : ℝ) :
    deriv (fun z : ℝ => synthStrip L h J c z y) x = ∑ i, c i*stripModeDx L h (J i) x y := by
  have hd : HasDerivAt (fun z : ℝ => synthStrip L h J c z y)
      (∑ i, c i*stripModeDx L h (J i) x y) x := by
    exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_stripMode_x L h (J i) x y).const_mul (c i)
  exact hd.deriv

theorem deriv_synthStrip_y (L h : ℝ) (J : ι → StripModeIndex) (c : ι → ℝ) (x y : ℝ) :
    deriv (synthStrip L h J c x) y = ∑ i, c i*stripModeDy L h (J i) x y := by
  have hd : HasDerivAt (synthStrip L h J c x)
      (∑ i, c i*stripModeDy L h (J i) x y) y := by
    exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_stripMode_y L h (J i) x y).const_mul (c i)
  exact hd.deriv

private theorem sums_two_products (c d f g v w : ι → ℝ) :
    (∑ i, c i*f i)*(∑ j, d j*g j) + (∑ i, c i*v i)*(∑ j, d j*w j) =
      ∑ i, ∑ j, (c i*d j)*(f i*g j + v i*w j) := by
  simp_rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem integral_bisum_of_continuous (a b : ℝ) (c d : ι → ℝ)
    (f : ι → ι → ℝ → ℝ) (hf : ∀ i j, Continuous (f i j)) :
    (∫ x in a..b, ∑ i, ∑ j, (c i*d j)*f i j x) =
      ∑ i, ∑ j, (c i*d j)*(∫ x in a..b, f i j x) := by
  have hsum i : Continuous (fun x : ℝ => ∑ j, (c i*d j)*f i j x) :=
    continuous_finset_sum Finset.univ fun j _ => continuous_const.mul (hf i j)
  rw [intervalIntegral.integral_finset_sum (fun i _ => (hsum i).intervalIntegrable a b)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finset_sum (fun j _ => (continuous_const.mul (hf i j)).intervalIntegrable a b)]
  apply Finset.sum_congr rfl
  intro j _
  exact intervalIntegral.integral_const_mul (c i*d j) (f i j)

theorem strip_trace_synth_expand (L h : ℝ) (J : ι → StripModeIndex) (c d : ι → ℝ) :
    stripTracePair L h (synthStrip L h J c) (synthStrip L h J d) =
      ∑ i, ∑ j, (c i*d j)*stripTracePair L h (stripMode L h (J i)) (stripMode L h (J j)) := by
  let f (i j : ι) (x : ℝ) :=
    stripMode L h (J i) x h*stripMode L h (J j) x h +
      stripMode L h (J i) x (-h)*stripMode L h (J j) x (-h)
  have hF i j : Continuous (f i j) :=
    ((continuous_stripMode_x L h (J i) h).mul (continuous_stripMode_x L h (J j) h)).add
      ((continuous_stripMode_x L h (J i) (-h)).mul (continuous_stripMode_x L h (J j) (-h)))
  calc
    _ = ∫ x in 0..L, ∑ i, ∑ j, (c i*d j)*f i j x := by
      unfold stripTracePair
      apply intervalIntegral.integral_congr
      intro x _
      unfold synthStrip f
      exact sums_two_products c d (fun i => stripMode L h (J i) x h)
        (fun j => stripMode L h (J j) x h) (fun i => stripMode L h (J i) x (-h))
        (fun j => stripMode L h (J j) x (-h))
    _ = _ := integral_bisum_of_continuous 0 L c d f hF

theorem strip_energy_synth_expand (L h : ℝ) (J : ι → StripModeIndex) (c d : ι → ℝ) :
    stripEnergyPair L h (synthStrip L h J c) (synthStrip L h J d) =
      ∑ i, ∑ j, (c i*d j)*stripEnergyPair L h (stripMode L h (J i)) (stripMode L h (J j)) := by
  let f (i j : ι) (x : ℝ) := ∫ y in -h..h, modeLocalEnergy L h (J i) (J j) x y
  have hF i j : Continuous (f i j) := continuous_verticalIntegral_modeLocalEnergy L h (J i) (J j)
  calc
    _ = ∫ x in 0..L, ∑ i, ∑ j, (c i*d j)*f i j x := by
      unfold stripEnergyPair
      apply intervalIntegral.integral_congr
      intro x _
      calc
        _ = ∫ y in -h..h, ∑ i, ∑ j, (c i*d j)*modeLocalEnergy L h (J i) (J j) x y := by
          apply intervalIntegral.integral_congr
          intro y _
          simp only [deriv_synthStrip_x,deriv_synthStrip_y,modeLocalEnergy]
          exact sums_two_products c d (fun i => stripModeDx L h (J i) x y)
            (fun j => stripModeDx L h (J j) x y) (fun i => stripModeDy L h (J i) x y)
            (fun j => stripModeDy L h (J j) x y)
        _ = _ := integral_bisum_of_continuous (-h) h c d
          (fun i j y => modeLocalEnergy L h (J i) (J j) x y)
          (fun i j => continuous_modeLocalEnergy_y L h (J i) (J j) x)
    _ = ∑ i, ∑ j, (c i*d j)*(∫ x in 0..L, f i j x) :=
      integral_bisum_of_continuous 0 L c d f hF
    _ = _ := by simp only [f,stripMode_energy_eq_integral_density]

theorem strip_trace_synth_diagonal {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (J : ι → StripModeIndex) (hJ : Function.Injective J) (c d : ι → ℝ) :
    stripTracePair L h (synthStrip L h J c) (synthStrip L h J d) =
      ∑ i, (c i*d i)*L := by
  classical
  rw [strip_trace_synth_expand]
  simp only [stripMode_trace_gram hL hh, hJ.eq_iff]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

theorem strip_energy_synth_diagonal {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (J : ι → StripModeIndex) (hJ : Function.Injective J) (c d : ι → ℝ) :
    stripEnergyPair L h (synthStrip L h J c) (synthStrip L h J d) =
      ∑ i, (c i*d i)*(stripModeEigen L h (J i)*L) := by
  classical
  rw [strip_energy_synth_expand]
  simp only [stripMode_energy_gram hL hh,hJ.eq_iff]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

theorem strip_form_synth_diagonal {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (t : ℝ) (J : ι → StripModeIndex) (hJ : Function.Injective J) (c : ι → ℝ) :
    stripForm L h t (synthStrip L h J c) =
      ∑ i, (stripModeEigen L h (J i)-t)*(L*(c i)^2) := by
  rw [stripForm,strip_energy_synth_diagonal hL hh J hJ,strip_trace_synth_diagonal hL hh J hJ,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem strip_form_synth_negative {L h t : ℝ} (hL : 0 < L) (hh : 0 < h)
    (J : ι → StripModeIndex) (hJ : Function.Injective J) (he : ∀ i, stripModeEigen L h (J i) < t)
    (c : ι → ℝ) (hc : c ≠ 0) : stripForm L h t (synthStrip L h J c) < 0 := by
  have hJ' : ∃ j, c j ≠ 0 := by
    classical
    by_contra hn
    apply hc
    funext i
    by_contra hi
    exact hn ⟨i,hi⟩
  obtain ⟨j,hj⟩ := hJ'
  rw [strip_form_synth_diagonal hL hh t J hJ]
  calc
    _ < ∑ _i : ι, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he i).le)
          (mul_nonneg hL.le (sq_nonneg (c i)))
      · exact ⟨j,Finset.mem_univ j,mul_neg_of_neg_of_pos (sub_neg.mpr (he j))
          (mul_pos hL (sq_pos_of_ne_zero hj))⟩
    _ = 0 := by simp

theorem stripForm_zero (L h t : ℝ) : stripForm L h t (0 : PlanarTest) = 0 := by
  simp [stripForm,stripTracePair,stripEnergyPair]

theorem synthStrip_injective_below {L h t : ℝ} (hL : 0 < L) (hh : 0 < h)
    (J : ι → StripModeIndex) (hJ : Function.Injective J)
    (he : ∀ i, stripModeEigen L h (J i) < t) : Function.Injective (synthStripLinear L h J) := by
  intro c d heq
  by_contra hne
  have hz : synthStripLinear L h J (c-d) = 0 := by rw [map_sub,heq,sub_self]
  have hn := strip_form_synth_negative hL hh J hJ he (c-d) (sub_ne_zero.mpr hne)
  change stripForm L h t (synthStripLinear L h J (c-d)) < 0 at hn
  rw [hz,stripForm_zero] at hn
  exact (lt_irrefl (0 : ℝ)) hn

theorem synthStrip_nontrivial_horizontal_trace {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (J : ι → StripModeIndex) (hJ : Function.Injective J) (c : ι → ℝ) (hc : c ≠ 0) :
    0 < stripTracePair L h (synthStrip L h J c) (synthStrip L h J c) := by
  have ha : ∃ i, c i ≠ 0 := by
    classical
    by_contra ha
    apply hc
    funext i
    by_contra hi
    exact ha ⟨i,hi⟩
  obtain ⟨j,hj⟩ := ha
  rw [strip_trace_synth_diagonal hL hh J hJ]
  calc
    0 = ∑ _i : ι, (0 : ℝ) := by simp
    _ < _ := by
      apply Finset.sum_lt_sum
      · intro i _
        exact mul_nonneg (mul_self_nonneg (c i)) hL.le
      · refine ⟨j,Finset.mem_univ j,?_⟩
        exact mul_pos (mul_self_pos.mpr hj) hL

theorem synthStrip_trace_separates_actual_rectangle {L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (J : ι → StripModeIndex) (hJ : Function.Injective J) (c : ι → ℝ) (hc : c ≠ 0) :
    ∃ x ∈ Set.Icc 0 L, synthStrip L h J c x h ≠ 0 ∨ synthStrip L h J c x (-h) ≠ 0 := by
  classical
  by_contra hn
  have ht (x : ℝ) (hx : x ∈ Set.Icc 0 L) : synthStrip L h J c x h = 0 := by
    by_contra hz
    exact hn ⟨x,hx,Or.inl hz⟩
  have hb (x : ℝ) (hx : x ∈ Set.Icc 0 L) : synthStrip L h J c x (-h) = 0 := by
    by_contra hz
    exact hn ⟨x,hx,Or.inr hz⟩
  have hz : stripTracePair L h (synthStrip L h J c) (synthStrip L h J c) = 0 := by
    unfold stripTracePair
    calc
      _ = ∫ _x in 0..L, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : x ∈ Set.Icc 0 L := by simpa [uIcc_of_le hL.le] using hx
        simp [ht x hx',hb x hx']
      _ = _ := by simp
  exact (ne_of_gt (synthStrip_nontrivial_horizontal_trace hL hh J hJ c hc)) hz

/-- A literal finite-dimensional continuous negative trial space.  This is the
Dirichlet-strip min-max witness; no spectrum or counting identity is a field. -/
theorem actual_rectangular_strip_negative_span {L h t : ℝ} (hL : 0 < L) (hh : 0 < h)
    (J : ι → StripModeIndex) (hJ : Function.Injective J)
    (he : ∀ i, stripModeEigen L h (J i) < t) :
    ∃ W : Submodule ℝ PlanarTest, Module.finrank ℝ W = Fintype.card ι ∧
      (∀ u ∈ W, ContDiff ℝ ⊤ (fun z : ℝ × ℝ => u z.1 z.2) ∧
        (∀ y, u 0 y = 0 ∧ u L y = 0)) ∧
      (∀ u ∈ W, u ≠ 0 → stripForm L h t u < 0) ∧
      (∀ u ∈ W, u ≠ 0 →
        ∃ x ∈ Set.Icc 0 L, u x h ≠ 0 ∨ u x (-h) ≠ 0) := by
  let F := synthStripLinear L h J
  have inj : Function.Injective F := synthStrip_injective_below hL hh J hJ he
  refine ⟨LinearMap.range F, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi]
  · rintro u ⟨c,rfl⟩
    exact ⟨smooth_synthStrip L h J c,synthStrip_dirichlet hL h J c⟩
  · rintro u ⟨c,rfl⟩ ha
    have hc : c ≠ 0 := fun hz => ha (by rw [hz,map_zero])
    exact strip_form_synth_negative hL hh J hJ he c hc
  · rintro u ⟨c,rfl⟩ ha
    have hc : c ≠ 0 := fun hz => ha (by rw [hz,map_zero])
    exact synthStrip_trace_separates_actual_rectangle hL hh J hJ c hc

#print axioms actual_rectangular_strip_negative_span

end SharpSteklov
