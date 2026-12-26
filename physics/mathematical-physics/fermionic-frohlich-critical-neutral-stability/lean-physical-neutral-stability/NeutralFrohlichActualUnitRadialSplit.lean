import NeutralFrohlichActualCoulombRadialIntegrability

/-! Actual unit short scalar split associated with a radial cutoff
of the physical inverse-square field. The cutoff is explicit data;
its derivative is not assumed independently. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace NeutralFrohlichGram

def coulombPrefactor : ℝ := (Real.pi*Real.sqrt Real.pi)⁻¹

def unitRadialShort (χ : ℝ→ℝ) (x : PhysSpace) : ℝ :=
  χ (‖x‖^2)*physicalCoulombField 0 x+2*coulombPrefactor*deriv χ (‖x‖^2)

def unitRadialLong (χ : ℝ→ℝ) (x : PhysSpace) : ℝ :=
  physicalCoulombField 0 x-unitRadialShort χ x

theorem unit_radial_split (χ : ℝ→ℝ) (x : PhysSpace) :
    physicalCoulombField 0 x=unitRadialLong χ x+unitRadialShort χ x := by
  unfold unitRadialLong; ring

theorem cutoff_deriv_zero_on_open_plateau (χ : ℝ→ℝ) (a b : ℝ)
    (hχ : ∀ t<a,χ t=b) {t : ℝ} (ht:t<a) : deriv χ t=0 := by
  have hh : χ =ᶠ[𝓝 t] (fun _=>b) := (gt_mem_nhds ht).mono fun u hu=>hχ u hu
  exact ((hasDerivAt_const t b).congr_of_eventuallyEq hh).deriv

theorem cutoff_deriv_zero_on_open_tail (χ : ℝ→ℝ) (a b : ℝ)
    (hχ : ∀ t>a,χ t=b) {t : ℝ} (ht:a<t) : deriv χ t=0 := by
  have hh : χ =ᶠ[𝓝 t] (fun _=>b) := (lt_mem_nhds ht).mono fun u hu=>hχ u hu
  exact ((hasDerivAt_const t b).congr_of_eventuallyEq hh).deriv

theorem unit_radial_short_exterior_zero (χ : ℝ→ℝ)
    (hχ : ∀ t>(1/4:ℝ),χ t=0) (x : PhysSpace) (hx:1≤‖x‖) :
    unitRadialShort χ x=0 := by
  have ht : (1/4:ℝ)<‖x‖^2 := by nlinarith only [hx,sq_nonneg (‖x‖-1)]
  simp [unitRadialShort,hχ _ ht,cutoff_deriv_zero_on_open_tail χ (1/4) 0 hχ ht]

theorem unit_radial_long_inner_zero (χ : ℝ→ℝ)
    (hχ : ∀ t<(1/16:ℝ),χ t=1) (x : PhysSpace) (hx:‖x‖≤1/8) :
    unitRadialLong χ x=0 := by
  have ht : ‖x‖^2<(1/16:ℝ) :=
    (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_lt (by norm_num)
  simp [unitRadialLong,unitRadialShort,hχ _ ht,cutoff_deriv_zero_on_open_plateau χ (1/16) 1 hχ ht]

theorem unit_radial_short_measurable (χ : ℝ→ℝ) (hχ:ContDiff ℝ 1 χ) :
    Measurable (unitRadialShort χ) := by
  have hd := hχ.continuous_deriv le_rfl
  unfold unitRadialShort physicalCoulombField
  exact (((hχ.continuous.comp (continuous_norm.pow 2)).measurable).mul
    (by fun_prop : Measurable (fun x : PhysSpace=>coulombPrefactor*(‖x-0‖^2)⁻¹))).add
    (((hd.comp (continuous_norm.pow 2)).measurable).const_mul _)

theorem unit_radial_long_measurable (χ : ℝ→ℝ) (hχ:ContDiff ℝ 1 χ) :
    Measurable (unitRadialLong χ) :=
  (by unfold physicalCoulombField;fun_prop : Measurable (physicalCoulombField 0)).sub
    (unit_radial_short_measurable χ hχ)

theorem unit_radial_short_integrable (χ : ℝ→ℝ) (hχ:ContDiff ℝ 1 χ)
    (hcut : ∀ t>(1/4:ℝ),χ t=0) (hχb:∀ t,|χ t|≤1)
    (D : ℝ) (hD:0≤D) (hDb:∀ t,|deriv χ t|≤D) :
    Integrable (unitRadialShort χ) volume := by
  let K:=Metric.closedBall (0:PhysSpace) 1
  have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hc : 0≤coulombPrefactor := by unfold coulombPrefactor;positivity
  have hI := physical_coulomb_unit_core_integrable 1 (by norm_num)
  have hC : IntegrableOn (fun _ : PhysSpace=>2*coulombPrefactor*D) K :=
    integrableOn_const ((IsCompact.measure_lt_top (μ:=volume) (isCompact_closedBall (0:PhysSpace) 1)).ne)
  have hG := (integrable_indicator_iff hK).2 (hI.add hC)
  apply hG.mono' (unit_radial_short_measurable χ hχ).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  by_cases hx:x∈K
  · rw [indicator_of_mem hx]
    change ‖unitRadialShort χ x‖≤physicalCoulombField 0 x+2*coulombPrefactor*D
    rw [Real.norm_eq_abs]
    unfold unitRadialShort
    have hp : 0≤physicalCoulombField 0 x:=by unfold physicalCoulombField;positivity
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hp,abs_mul,abs_of_nonneg (by positivity : 0≤2*coulombPrefactor)]
    linarith only [mul_le_mul_of_nonneg_right (hχb (‖x‖^2)) hp,
      mul_le_mul_of_nonneg_left (hDb (‖x‖^2)) (show 0≤2*coulombPrefactor by positivity)]
  · have h : 1≤‖x‖ := le_of_lt (lt_of_not_ge (show ¬‖x‖≤1 from fun hy=>hx (by simpa [K,Metric.mem_closedBall,dist_zero_right] using hy)))
    rw [indicator_of_notMem hx,unit_radial_short_exterior_zero χ hcut x h, norm_zero]

theorem unit_radial_long_bounded (χ : ℝ→ℝ)
    (hcut:∀ t<(1/16:ℝ),χ t=1) (hχb:∀ t,|χ t|≤1)
    (D : ℝ) (hD:0≤D) (hDb:∀ t,|deriv χ t|≤D) (x : PhysSpace) :
    |unitRadialLong χ x|≤coulombPrefactor*(128+2*D) := by
  have hc : 0≤coulombPrefactor := by unfold coulombPrefactor;positivity
  by_cases hx:‖x‖≤1/8
  · rw [unit_radial_long_inner_zero χ hcut x hx,abs_zero]
    positivity
  · have hn : 0<‖x‖ := (by norm_num : (0:ℝ)<1/8).trans (lt_of_not_ge hx)
    have hsq : (1/64:ℝ)≤‖x‖^2 := by
      have h:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) (le_of_lt (lt_of_not_ge hx)) 2
      norm_num at h ⊢
      exact h
    have hInv : (‖x‖^2)⁻¹≤64 := by
      have h:=inv_anti₀ (by norm_num : (0:ℝ)<1/64) hsq
      norm_num at h ⊢
      exact h
    have hp : 0≤physicalCoulombField 0 x:=by unfold physicalCoulombField;positivity
    have hP : physicalCoulombField 0 x≤64*coulombPrefactor := by
      unfold physicalCoulombField coulombPrefactor at *
      rw [sub_zero,mul_comm 64]
      exact mul_le_mul_of_nonneg_left hInv hc
    have hχ2 : |1-χ (‖x‖^2)|≤2 := by
      have hh := abs_le.mp (hχb (‖x‖^2))
      exact abs_le.mpr ⟨by linarith only [hh.2],by linarith only [hh.1]⟩
    have he : unitRadialLong χ x=(1-χ (‖x‖^2))*physicalCoulombField 0 x-2*coulombPrefactor*deriv χ (‖x‖^2) := by
      unfold unitRadialLong unitRadialShort;ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hp,abs_mul,abs_of_nonneg (by positivity : 0≤2*coulombPrefactor)]
    linarith only [mul_le_mul_of_nonneg_right hχ2 hp,hP,
      mul_le_mul_of_nonneg_left (hDb (‖x‖^2)) (show 0≤2*coulombPrefactor by positivity)]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.unit_radial_split
#print axioms NeutralFrohlichGram.unit_radial_short_exterior_zero
#print axioms NeutralFrohlichGram.unit_radial_long_inner_zero
#print axioms NeutralFrohlichGram.unit_radial_short_integrable
#print axioms NeutralFrohlichGram.unit_radial_long_bounded
