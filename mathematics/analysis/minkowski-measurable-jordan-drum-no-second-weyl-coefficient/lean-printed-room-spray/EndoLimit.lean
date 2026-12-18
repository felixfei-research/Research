import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import EndoStrict
import EndoContinuity
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace EndoSpray
local notation "vpos" => volume.restrict (Ioi (0:ℝ))

def pair (m : Bool) : ℝ → ℝ := if m then pairA else pairB

theorem pair_meas (m : Bool) : Measurable (pair m) := by
  have hrec (w : ℝ) (hw : 0 < w) : Measurable (remainder w) :=
    (measurable_count hw).sub ((measurable_const.mul measurable_id).div_const _)
  cases m <;> simp only [pair,Bool.false_eq_true, if_false, if_true]
  · exact measurable_const.mul (hrec _ (by norm_num))
  · exact (hrec _ (by norm_num)).add (hrec _ (by norm_num))
 
theorem remainder_neg_linear {w v : ℝ} (hw : 0 < w) :
    -remainder w v ≤ w*v/(4*Real.pi) := by
  unfold remainder count
  linarith only [Nat.cast_nonneg (α:=ℝ) (rectCount (Real.pi/w) Real.pi v)]

theorem pair_bound {v : ℝ} (hv : 0 ≤ v) (m : Bool) :
    ‖pair m v‖ ≤ 5*Real.sqrt v ∧ ‖pair m v‖ ≤ 5*v := by
  have hA := bounds_count (w:=1) zero_lt_one hv
  have hB := bounds_count (w:=3/2) (by norm_num) hv
  have hC := bounds_count (w:=5/4) (by norm_num) hv
  have hA' := remainder_neg_linear (w:=1) (v:=v) zero_lt_one
  have hB' := remainder_neg_linear (w:=3/2) (v:=v) (by norm_num)
  have hC' := remainder_neg_linear (w:=5/4) (v:=v) (by norm_num)
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have sqp : Real.sqrt v / Real.pi ≤ Real.sqrt v := div_le_self (Real.sqrt_nonneg _) hπ
  have vp : v/(4*Real.pi) ≤ v := div_le_self hv (by linarith)
  cases m
  · simp only [pair,Bool.false_eq_true,if_false,pairB,Real.norm_eq_abs]
    rw [abs_of_nonpos (by linarith only [hC.1])]
    constructor
    · have hh := hC.2
      simp only [div_mul_eq_mul_div, mul_div_assoc] at hh
      linarith only [hh,sqp,Real.sqrt_nonneg v]
    · simp only [mul_div_assoc] at hC'
      linarith only [hC',vp,hv]
  · simp only [pair,if_true,pairA,Real.norm_eq_abs]
    rw [abs_of_nonpos (by linarith only [hA.1,hB.1])]
    constructor
    · have ha := hA.2
      have hb := hB.2
      simp only [div_mul_eq_mul_div, mul_div_assoc] at ha hb
      linarith only [ha,hb,sqp,Real.sqrt_nonneg v]
    · simp only [mul_div_assoc] at hA' hB'
      linarith only [hA',hB',vp,hv]

def badEnergies : Set ℝ := ⋃ w : Fin 3,
  range (rectEigen (Real.pi/((![1,3/2,5/4] : Fin 3 → ℝ) w)) Real.pi)

theorem bad_countable : badEnergies.Countable := countable_iUnion fun _ => countable_range _

theorem pair_continuousAt {v : ℝ} (hv : v ∉ badEnergies) (m : Bool) :
    ContinuousAt (pair m) v := by
  have hr (i : Fin 3) :
      ContinuousAt (remainder ((![1,3/2,5/4] : Fin 3 → ℝ) i)) v := by
    let w := (![1,3/2,5/4] : Fin 3 → ℝ) i
    have hw : 0 < w := by fin_cases i <;> norm_num [w]
    have hv' : v ∉ range (rectEigen (Real.pi/w) Real.pi) :=
      fun hh => hv (mem_iUnion.mpr ⟨i,hh⟩)
    have H := rectCount_locally_constant (div_pos Real.pi_pos hw) Real.pi_pos hv'
    have hc : ContinuousAt (count w) v := (tendsto_const_nhds (x:=count w v)).congr' H.symm
    exact hc.sub ((continuousAt_const.mul continuousAt_id).div_const _)
  cases m
  · exact continuousAt_const.mul (hr 2)
  · exact (hr 0).add (hr 1)

theorem bad_scaled_ae {D : ℝ} (hD : 0 < D) :
    ∀ᵐ t ∂vpos, t^(-2/D) ∉ badEnergies := by
  let bad := Ioi (0:ℝ) ∩ (fun t : ℝ => t^(-2/D)) ⁻¹' badEnergies
  have hI : InjOn (fun t : ℝ => t^(-2/D)) bad :=
    (Real.rpow_left_injOn (show -2/D ≠ 0 by positivity)).mono
      (fun _ ht => (show (0:ℝ)<_ from ht.1).le)
  have hb : bad.Countable := (show MapsTo (fun t : ℝ => t^(-2/D)) bad badEnergies from
    fun _ ht => ht.2).countable_of_injOn hI bad_countable
  have H : vpos bad = 0 := le_antisymm
    (((Measure.restrict_le_self : vpos ≤ volume) bad).trans_eq (hb.measure_zero volume)) bot_le
  have H' : ∀ᵐ t ∂vpos, t ∉ bad := ae_iff.mpr (by simpa only [not_not] using H)
  filter_upwards [ae_restrict_mem measurableSet_Ioi,H'] with t ht hn
  exact fun hh => hn ⟨ht,hh⟩

def stepDom (D K t : ℝ) : ℝ :=
  if t ≤ 1 then 5*Real.sqrt K*t^(-1/D) else 5*K*t^(-2/D)

theorem stepDom_integrable {D K : ℝ} (hD₁ : 1 < D) (hD₂ : D < 2) :
    Integrable (stepDom D K) vpos := by
  have hD : 0 < D := by linarith
  have hr₁ : -1 < -1/D := (lt_div_iff₀ hD).2 (by linarith)
  have hr₂ : -2/D < -1 := (div_lt_iff₀ hD).2 (by linarith)
  have h₁₀ : IntegrableOn (fun t : ℝ => t^(-1/D)) (Ioc (0:ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ:=volume) (zero_le_one : (0:ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) hr₁)
  have h₂₀ : IntegrableOn (fun t : ℝ => t^(-2/D)) (Ioi (1:ℝ)) volume :=
    (integrableOn_Ioi_rpow_iff (s:= -2/D) zero_lt_one).2 hr₂
  have h₁ : IntegrableOn (stepDom D K) (Ioc (0:ℝ) 1) volume :=
    IntegrableOn.congr_fun (h₁₀.const_mul (5*Real.sqrt K)) (fun t ht => by simp [stepDom,ht.2]) measurableSet_Ioc
  have h₂ : IntegrableOn (stepDom D K) (Ioi (1:ℝ)) volume :=
    IntegrableOn.congr_fun (h₂₀.const_mul (5*K)) (fun t ht => by simp [stepDom,not_le.mpr (show (1:ℝ)<t from ht)]) measurableSet_Ioi
  have h := h₁.union h₂
  rwa [Ioc_union_Ioi_eq_Ioi zero_le_one] at h


theorem stepDom_bounds {D K t v : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    (hv : 0 ≤ v) (hbound : v ≤ K*t^(-2/D)) (m : Bool) :
    ‖pair m v‖ ≤ stepDom D K t := by
  have H := pair_bound hv m
  unfold stepDom
  split
  · refine H.1.trans ?_
    have hh := Real.sqrt_le_sqrt hbound
    rw [Real.sqrt_mul hK, show Real.sqrt (t^(-2/D)) = (t^(-2/D))^(1/2:ℝ) from Real.sqrt_eq_rpow _,
      ← Real.rpow_mul ht.le] at hh
    have he : (-2/D)*(1/2:ℝ) = -1/D := by ring
    rw [he] at hh
    linarith
  · exact H.2.trans (by linarith)

theorem pair_spray_DCT {D K : ℝ} (hD₁ : 1 < D) (hD₂ : D < 2) (hK : 0 ≤ K)
    (x : ℕ → ℝ → ℝ) (hm : ℕ → ℝ → Bool) (m : Bool)
    (hmeas : ∀ n, Measurable (x n)) (hmmeas : ∀ n, Measurable (hm n))
    (hx : ∀ n t, 0 < t → 0 ≤ x n t ∧ x n t ≤ K*t^(-2/D))
    (hxt : ∀ t > 0, Tendsto (fun n => x n t) atTop (𝓝 (t^(-2/D))))
    (hmt : ∀ t > 0, ∀ᶠ n in atTop, hm n t = m) :
    Tendsto (fun n => ∫ t, pair (hm n t) (x n t) ∂vpos) atTop
      (𝓝 (∫ t, pair m (t^(-2/D)) ∂vpos)) := by
  classical
  apply tendsto_integral_filter_of_dominated_convergence (stepDom D K)
  · apply Filter.Eventually.of_forall
    intro n
    apply Measurable.aestronglyMeasurable
    letI : DecidablePred (fun t : ℝ => hm n t ∈ ({true}:Set Bool)) := Classical.decPred _
    have hr : Measurable (fun t => if hm n t ∈ ({true}: Set Bool)
        then pair true (x n t) else pair false (x n t)) :=
      ((pair_meas true).comp (hmeas n)).ite ((hmmeas n) (measurableSet_singleton true))
        ((pair_meas false).comp (hmeas n))
    have he : (fun t => pair (hm n t) (x n t)) = fun t =>
      if hm n t ∈ ({true}:Set Bool) then pair true (x n t) else pair false (x n t) := by
      funext t
      by_cases h : hm n t = true <;> simp [h,pair]
    exact he.symm ▸ hr
  · apply Filter.Eventually.of_forall
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact stepDom_bounds ht hK (hx n t ht).1 (hx n t ht).2 _
  · exact stepDom_integrable hD₁ hD₂
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,bad_scaled_ae (by linarith : 0 < D)] with t ht hbad
    exact ((pair_continuousAt hbad m).tendsto.comp (hxt t ht)).congr'
      ((hmt t ht).mono fun n hn => by simp [hn])
#print axioms pair_spray_DCT
