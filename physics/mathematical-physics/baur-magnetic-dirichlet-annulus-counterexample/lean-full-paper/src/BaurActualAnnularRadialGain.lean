import BaurKummerFiniteBranch
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace BaurAnnulus
set_option maxHeartbeats 2000000

theorem baur_actual_annular_radial_gain (n : ℕ) (hn : 3≤n) {β : ℝ} (hβ : (n:ℝ)≤β)
    (E : BaurLiteralModes n β) (t : Fin n) (ht : t.val=n-1) :
    ∀ᶠ α in 𝓝[>] (0:ℝ),∀ (ha : 0<α) (F : BaurLiteralModes n (β+α)) (m : Fin n),
      actualGeneralTrialRayleigh m.val α (β+α) (F.value m) (F.mode m).toActualRegularRadialEigen < E.value t := by
  have hβ3 : 3≤β := (show (3:ℝ)≤n by exact_mod_cast hn).trans hβ
  have hβ0 : 0<β := by linarith
  let W := Real.exp (-(3/2))
  let M := W*(1/2)^2*(3/2-1)
  have hW : 0<W := Real.exp_pos _
  have hM : 0<M := by dsimp [M];positivity
  let D := -(p t.val β*(E.mode t).dv β)/((β+1)*(∫ x in (0:ℝ)..β,w t.val x))
  have hD : 0<D := by
    have hp : 0<p t.val β := by unfold p;positivity
    have hd := actual_positive_radial_deriv_neg t.val β (E.value t) (E.mode t) β hβ0 le_rfl
    have hI : 0<(∫ x in (0:ℝ)..β,w t.val x) := by
      apply intervalIntegral.integral_pos hβ0 (w_continuous _).continuousOn
      · intro x hx;exact actual_radial_weight_nonneg _ x hx.1.le
      · exact ⟨β/2,⟨by linarith,by linarith⟩,actual_radial_weight_pos _ _ (by linarith)⟩
    dsimp [D]
    exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hp hd)) (mul_pos (by linarith) hI)
  have hTarget := actual_general_cutoff_error_smaller_than_linear t.val (by omega) 1 M D hM hD
  have hOrder := baur_literal_modes_strict n hβ0 E
  have hLow (m : Fin n) : m<t→∀ᶠ α in 𝓝[>] (0:ℝ),
      E.value m+actualGeneralCutoffError m.val α 1/M<E.value t := by
    intro hm
    have hE := actual_general_cutoff_error_div_tendsto m.val 1 M
    have H := tendsto_const_nhds (x:=E.value m) |>.add hE
    exact H.eventually (Iio_mem_nhds (by simpa using hOrder hm))
  have hAll : ∀ᶠ α in 𝓝[>] (0:ℝ),∀ m:Fin n,m<t→
      E.value m+actualGeneralCutoffError m.val α 1/M<E.value t := by
    simp only [eventually_all]
    exact hLow
  have hαhalf : ∀ᶠ α in 𝓝[>] (0:ℝ),α<1/2 :=
    (show Tendsto (fun α:ℝ=>α) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num))
  filter_upwards [hTarget,hAll,hαhalf] with α hT hL hsmall
  intro hα F m
  have hb : 3≤β+α := by linarith
  have hB := baur_literal_middle_bound m.val hb (F.mode m) (F.upper m) (F.literal m)
  have hR := actual_general_trial_rayleigh_bound m.val α (β+α) (F.value m)
    1 1 (3/2) (1/2) W (F.mode m).toActualRegularRadialEigen hα hsmall.le le_rfl (by norm_num)
    (by linarith) (by norm_num) hW (by norm_num) hB.1
    (fun x hx=>actual_general_weight_lower_on_middle m.val 1 (3/2) le_rfl x hx) hB.2
  change actualGeneralTrialRayleigh m.val α (β+α) (F.value m) (F.mode m).toActualRegularRadialEigen
      ≤F.value m+actualGeneralCutoffError m.val α 1/M at hR
  by_cases hm : m=t
  · subst m
    obtain ⟨d,hd,he,hGain⟩ := baur_kummer_radius_linear_gain t.val hβ0
      (show β<β+α by linarith) (show β+α≤β+1 by linarith) (E.mode t) (F.mode t)
      (F.upper t) (F.literal t)
    have hEq : d=D := he
    rw [hEq,show β+α-β=α by ring] at hGain
    exact hR.trans_lt (by linarith)
  · have hmt : m<t := by
      apply Fin.lt_iff_val_lt_val.mpr
      have hne : m.val≠t.val := fun h=>hm (Fin.ext h)
      have hml := m.isLt
      omega
    have hcmp := baur_positive_radius_order m.val hβ0 (show β<β+α by linarith) (E.mode m) (F.mode m)
    exact hR.trans_lt (by linarith [hL m hmt])

#print axioms baur_actual_annular_radial_gain
end BaurAnnulus
