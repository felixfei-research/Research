import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory ENNReal
open scoped Topology Interval
namespace BCCCloud

abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable def chart (p : ℝ × ℝ) : R3 :=
  WithLp.toLp 2 ![Real.sqrt (1-p.1^2)*Real.cos p.2,
    Real.sqrt (1-p.1^2)*Real.sin p.2, p.1]

theorem chart_continuous : Continuous chart := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

def rect : Set (ℝ × ℝ) := Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc 0 (2*Real.pi)
theorem rect_compact : IsCompact rect := isCompact_Icc.prod isCompact_Icc
noncomputable def param : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (4*Real.pi))⁻¹ • (volume.restrict rect)

theorem rect_volume : volume rect = ENNReal.ofReal (4*Real.pi) := by
  change (volume.prod volume) (_ ×ˢ _) = _
  rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

instance param_prob : IsProbabilityMeasure param := by
  constructor
  rw [param, Measure.smul_apply, Measure.restrict_apply_univ, rect_volume]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

theorem integrable_param {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Integrable f param :=
  (hf.continuousOn.integrableOn_compact rect_compact).smul_measure
     (ENNReal.inv_ne_top.mpr (by positivity))

theorem continuous_param_integral {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] {f : X → ℝ × ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ p, f x p ∂param) := by
  simp only [param, integral_smul_measure, smul_eq_mul]
  exact continuous_const.mul (continuous_parametric_integral_of_continuous hf rect_compact)

noncomputable def jump (r : ℝ) (x : R3) (p : ℝ × ℝ) : R3 := x + r • chart p

theorem jump_continuous (r : ℝ) (x : R3) : Continuous (jump r x) :=
  continuous_const.add (continuous_const.smul chart_continuous)

noncomputable def integrand (V : R3 → ℝ) (f : ℝ × R3 → ℝ) (txs : (ℝ × R3) × ℝ) : ℝ :=
  (txs.1.1-txs.2)*∫ p, V (jump (txs.1.1-txs.2) txs.1.2 p) *
    f (txs.2,jump (txs.1.1-txs.2) txs.1.2 p) ∂param

theorem integrand_continuous (V : R3 → ℝ) (f : ℝ × R3 → ℝ)
    (hV : Continuous V) (hf : Continuous f) : Continuous (integrand V f) := by
  unfold integrand
  apply Continuous.mul (by fun_prop)
  apply continuous_param_integral
  have hJ : Continuous (fun bp : ((ℝ × R3) × ℝ) × (ℝ × ℝ) =>
      jump (bp.1.1.1-bp.1.2) bp.1.1.2 bp.2) := by
    unfold jump
    have hSC : Continuous (fun bp : ((ℝ × R3) × ℝ) × (ℝ × ℝ) => chart bp.2) :=
      chart_continuous.comp continuous_snd
    exact Continuous.add (by fun_prop) (Continuous.smul (by fun_prop) hSC)
  exact (hV.comp hJ).mul (hf.comp ((continuous_snd.comp continuous_fst).prodMk hJ))

noncomputable def duhamel (V : R3 → ℝ) (f : ℝ × R3 → ℝ) (tx : ℝ × R3) : ℝ :=
  ∫ s in (0:ℝ)..tx.1, integrand V f (tx,s)

theorem duhamel_continuous (V : R3 → ℝ) (f : ℝ × R3 → ℝ)
    (hV : Continuous V) (hf : Continuous f) : Continuous (duhamel V f) := by
  have hg := integrand_continuous V f hV hf
  have hcomp : Continuous (fun pair : (ℝ × R3) × ℝ =>
      integrand V f (pair.1,pair.1.1*pair.2)) :=
    hg.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_fst).mul continuous_snd))
  have h0 := continuous_parametric_integral_of_continuous
    (μ := volume) (f := fun tx u => integrand V f (tx,tx.1*u)) hcomp (s := Set.Icc (0:ℝ) 1) isCompact_Icc
  have h1 : Continuous (fun tx : ℝ × R3 =>
      ∫ u in Set.Ioc (0:ℝ) 1, integrand V f (tx,tx.1*u)) := by
    convert h0 using 1
    ext tx
    rw [integral_Icc_eq_integral_Ioc]
  convert continuous_fst.mul h1 using 1
  ext tx
  rw [duhamel, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have h := intervalIntegral.smul_integral_comp_mul_left (fun s => integrand V f (tx,s))
    (a := 0) (b := 1) tx.1
  simpa [smul_eq_mul] using h.symm

noncomputable def duhamelIter (V : R3 → ℝ) : ℕ → ℝ × R3 → ℝ
  | 0 => fun _ => 1
  | n+1 => duhamel V (duhamelIter V n)

theorem duhamelIter_continuous (V : R3 → ℝ) (hV : Continuous V) (n : ℕ) :
    Continuous (duhamelIter V n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact duhamel_continuous V (duhamelIter V n) hV ih

#print axioms BCCCloud.duhamel_continuous
#print axioms BCCCloud.duhamelIter_continuous
theorem integral_power_zero (t : ℝ) (n : ℕ) :
    (∫ s in (0:ℝ)..t,s^n) = t^(n+1)/((n:ℝ)+1) := by
  have hn : ((n:ℝ)+1) ≠ 0 := by positivity
  have hi : IntervalIntegrable (fun s : ℝ => s^n) volume 0 t :=
    (continuous_pow _).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => (((n:ℝ)+1)⁻¹)*s^(n+1))
    (fun x _ => by
      convert (hasDerivAt_pow (n+1) x).const_mul (((n:ℝ)+1)⁻¹) using 1
      simp only [Nat.cast_add,Nat.cast_one, Nat.add_sub_cancel]
      field_simp)
    hi
  simpa [div_eq_mul_inv, mul_comm, zero_pow (Nat.succ_ne_zero _)] using he

theorem volterra_factorial (t : ℝ) (n : ℕ) :
    (∫ s in (0:ℝ)..t, (t-s)*s^n/(n.factorial:ℝ)) = t^(n+2)/((n+2).factorial:ℝ) := by
  have h1 : IntervalIntegrable (fun s : ℝ => t*s^n) volume 0 t :=
    (show Continuous (fun s : ℝ => t*s^n) by fun_prop).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s : ℝ => s^(n+1)) volume 0 t :=
    (continuous_pow _).intervalIntegrable _ _
  have hn1 : (n:ℝ)+1 ≠ 0 := by positivity
  have hn2 : (n:ℝ)+1+1 ≠ 0 := by positivity
  have hnFac : (n.factorial:ℝ) ≠ 0 := by positivity
  calc
    _ = (∫ s in (0:ℝ)..t, (n.factorial:ℝ)⁻¹ * (t*s^n-s^(n+1))) := by
      congr 1
      funext s
      rw [pow_succ, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, integral_power_zero, integral_power_zero]
      simp only [Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul]
      rw [pow_succ t (n+1)]
      field_simp
      ring

set_option maxHeartbeats 1200000 in
theorem duhamelIter_factorial (V : R3 → ℝ) (hV : Continuous V) (M : ℝ) (hM : 0 ≤ M)
    (hVM : ∀ x, 0 ≤ V x ∧ V x ≤ M) (n : ℕ) (t : ℝ) (x : R3) (ht : 0 ≤ t) :
    0 ≤ duhamelIter V n (t,x) ∧
      duhamelIter V n (t,x) ≤ M^n*t^(2*n)/((2*n).factorial:ℝ) := by
  induction n generalizing t x with
  | zero => simp [duhamelIter]
  | succ n ih =>
    change 0 ≤ duhamel V (duhamelIter V n) (t,x) ∧
      duhamel V (duhamelIter V n) (t,x) ≤ M^(n+1)*t^(2*(n+1))/((2*(n+1)).factorial:ℝ)
    let f := duhamelIter V n
    have hf : Continuous f := duhamelIter_continuous V hV n
    have hMass : ∀ s ∈ Set.Icc (0:ℝ) t,
      0 ≤ (∫ p, V (jump (t-s) x p)*f (s,jump (t-s) x p) ∂param) ∧
      (∫ p, V (jump (t-s) x p)*f (s,jump (t-s) x p) ∂param) ≤
        M^(n+1) * s^(2*n) / ((2*n).factorial:ℝ) := by
      intro s hs
      have hJ := jump_continuous (t-s) x
      have hi : Integrable (fun p => V (jump (t-s) x p)*f (s,jump (t-s) x p)) param :=
        integrable_param ((hV.comp hJ).mul (hf.comp (continuous_const.prodMk hJ)))
      constructor
      · exact integral_nonneg (fun p => mul_nonneg (hVM _).1 (ih s _ hs.1).1)
      · have h := integral_mono hi (integrable_const (M^(n+1)*s^(2*n)/((2*n).factorial:ℝ)))
          (fun p => calc
            _ ≤ M * (M^n*s^(2*n)/((2*n).factorial:ℝ)) :=
              mul_le_mul (hVM _).2 (ih s _ hs.1).2 (ih s _ hs.1).1 hM
            _ = _ := by rw [pow_succ]; ring)
        simpa using h
    change 0 ≤ duhamel V f (t,x) ∧
      duhamel V f (t,x) ≤ M^(n+1)*t^(2*(n+1))/((2*(n+1)).factorial:ℝ)
    unfold duhamel
    refine ⟨intervalIntegral.integral_nonneg ht (fun s hs =>
      mul_nonneg (sub_nonneg.mpr hs.2) (hMass s hs).1),?_⟩
    have hCont : Continuous (fun s : ℝ => M^(n+1) *
      ((t-s)*s^(2*n)/((2*n).factorial:ℝ))) := by fun_prop
    calc
      _ ≤ ∫ s in (0:ℝ)..t, M^(n+1) * ((t-s)*s^(2*n)/((2*n).factorial:ℝ)) := by
        have hF : Continuous (fun s : ℝ => integrand V f ((t,x),s)) :=
          (integrand_continuous V f hV hf).comp (continuous_const.prodMk continuous_id)
        refine intervalIntegral.integral_mono_on (μ := volume) ht
          (hF.intervalIntegrable 0 t) (hCont.intervalIntegrable 0 t) ?_
        · intro s hs
          have hh := mul_le_mul_of_nonneg_left (hMass s hs).2 (sub_nonneg.mpr hs.2)
          change (t-s)*(∫ p, V (jump (t-s) x p)*f (s,jump (t-s) x p) ∂param) ≤ _
          convert hh using 1
          ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, volterra_factorial]
        rw [show 2*(n+1) = 2*n+2 by omega]
        ring

theorem duhamelIter_summable (V : R3 → ℝ) (hV : Continuous V) (M : ℝ) (hM : 0 ≤ M)
    (hVM : ∀ x, 0 ≤ V x ∧ V x ≤ M) (t : ℝ) (x : R3) (ht : 0 ≤ t) :
    Summable (fun n => duhamelIter V n (t,x)) := by
  have h := (Real.summable_pow_div_factorial (Real.sqrt M*t)).comp_injective
    (show Function.Injective (fun n : ℕ => 2*n) from fun a b hab => by dsimp at hab; omega)
  apply Summable.of_nonneg_of_le (fun n => (duhamelIter_factorial V hV M hM hVM n t x ht).1) ?_ h
  intro n
  change duhamelIter V n (t,x) ≤ (Real.sqrt M*t)^(2*n)/((2*n).factorial:ℝ)
  rw [mul_pow, pow_mul (Real.sqrt M), Real.sq_sqrt hM]
  exact (duhamelIter_factorial V hV M hM hVM n t x ht).2

#print axioms BCCCloud.duhamelIter_factorial
#print axioms BCCCloud.duhamelIter_summable
noncomputable def freeVelocity (g : R3 → ℝ) (tx : ℝ × R3) : ℝ :=
  tx.1 * ∫ p, g (jump tx.1 tx.2 p) ∂param

theorem freeVelocity_continuous (g : R3 → ℝ) (hg : Continuous g) :
    Continuous (freeVelocity g) := by
  unfold freeVelocity
  apply continuous_fst.mul
  apply continuous_param_integral
  have hJ : Continuous (fun txp : (ℝ × R3) × (ℝ × ℝ) =>
      jump txp.1.1 txp.1.2 txp.2) := by
    unfold jump
    exact Continuous.add (by fun_prop)
      (Continuous.smul (by fun_prop) (chart_continuous.comp continuous_snd))
  exact hg.comp hJ

theorem duhamel_mul_const (V : R3 → ℝ) (f : ℝ × R3 → ℝ) (C : ℝ)
    (tx : ℝ × R3) :
    duhamel V (fun y => C*f y) tx = C*duhamel V f tx := by
  simp only [duhamel, ← intervalIntegral.integral_const_mul, integrand]
  congr 1
  funext s
  simp_rw [show ∀ p : ℝ × ℝ, V (jump (tx.1-s) tx.2 p) *
      (C*f (s,jump (tx.1-s) tx.2 p)) =
      C*(V (jump (tx.1-s) tx.2 p)*f (s,jump (tx.1-s) tx.2 p)) by
      intro p; ring]
  rw [integral_const_mul]
  ring

theorem duhamel_mono_on (V : R3 → ℝ) (f g : ℝ × R3 → ℝ)
    (hV : Continuous V) (hV0 : ∀ x, 0 ≤ V x) (hf : Continuous f) (hg : Continuous g)
    (t : ℝ) (x : R3) (ht : 0 ≤ t) (hfg : ∀ s ∈ Set.Icc (0:ℝ) t, ∀ y, f (s,y) ≤ g (s,y)) :
    duhamel V f (t,x) ≤ duhamel V g (t,x) := by
  unfold duhamel
  apply intervalIntegral.integral_mono_on ht
  · exact ((integrand_continuous V f hV hf).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact ((integrand_continuous V g hV hg).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  intro s hs
  unfold integrand
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.2)
  have hJ := jump_continuous (t-s) x
  apply integral_mono
  · exact integrable_param ((hV.comp hJ).mul (hf.comp (continuous_const.prodMk hJ)))
  · exact integrable_param ((hV.comp hJ).mul (hg.comp (continuous_const.prodMk hJ)))
  · intro a
    exact mul_le_mul_of_nonneg_left (hfg s hs _) (hV0 _)

noncomputable def velocityIter (V g : R3 → ℝ) : ℕ → ℝ × R3 → ℝ
  | 0 => freeVelocity g
  | n+1 => duhamel V (velocityIter V g n)

theorem velocityIter_continuous (V g : R3 → ℝ) (hV : Continuous V) (hg : Continuous g)
    (n : ℕ) : Continuous (velocityIter V g n) := by
  induction n with
  | zero => exact freeVelocity_continuous g hg
  | succ _ ih => exact duhamel_continuous V _ hV ih

set_option maxHeartbeats 1200000 in
theorem velocityIter_comparison (V g : R3 → ℝ) (hV : Continuous V) (hg : Continuous g)
    (hV0 : ∀ x, 0 ≤ V x) (C : ℝ) (_hC : 0 ≤ C) (hG : ∀ x, 0 ≤ g x ∧ g x ≤ C)
    (T : ℝ) (n : ℕ) (t : ℝ) (x : R3) (ht : t ∈ Set.Icc 0 T) :
    0 ≤ velocityIter V g n (t,x) ∧
      velocityIter V g n (t,x) ≤ (T*C)*duhamelIter V n (t,x) := by
  induction n generalizing t x with
  | zero =>
    change 0 ≤ freeVelocity g (t,x) ∧ freeVelocity g (t,x) ≤ T*C*1
    unfold freeVelocity
    have hJ := jump_continuous t x
    have hil : Integrable (g ∘ jump t x) param :=
      integrable_param (hg.comp hJ)
    have h1 : (∫ p, g (jump t x p) ∂param) ≤ C := by
      have hmono := integral_mono hil (integrable_const C) (fun p => (hG (jump t x p)).2)
      simpa [Function.comp_def] using hmono
    have h2 : 0 ≤ ∫ p, g (jump t x p) ∂param :=
      integral_nonneg (fun p => (hG (jump t x p)).1)
    simpa only [mul_one] using And.intro (mul_nonneg ht.1 h2) (mul_le_mul ht.2 h1 h2 (ht.1.trans ht.2))
  | succ n ih =>
    change 0 ≤ duhamel V _ (t,x) ∧ duhamel V _ (t,x) ≤ T*C*duhamel V _ (t,x)
    constructor
    · have hh := duhamel_mono_on V (fun _ => 0) (velocityIter V g n) hV hV0
        continuous_const (velocityIter_continuous V g hV hg n) t x ht.1
        (fun s hs y => (ih s y ⟨hs.1,hs.2.trans ht.2⟩).1)
      simpa [duhamel, integrand] using hh
    · rw [← duhamel_mul_const]
      exact duhamel_mono_on V (velocityIter V g n)
        (fun tx => (T*C)*duhamelIter V n tx) hV hV0
        (velocityIter_continuous V g hV hg n)
        (continuous_const.mul (duhamelIter_continuous V hV n))
        t x ht.1 (fun s hs y => (ih s y ⟨hs.1,hs.2.trans ht.2⟩).2)

theorem velocity_sum_comparison (V g : R3 → ℝ) (hV : Continuous V) (hg : Continuous g)
    (hV0 : ∀ x, 0 ≤ V x) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ x, 0 ≤ g x ∧ g x ≤ C) (T t : ℝ) (x : R3) (ht : t ∈ Set.Icc 0 T)
    (hs : Summable (fun n => duhamelIter V n (t,x))) :
    Summable (fun n => velocityIter V g n (t,x)) ∧
      (∑' n, velocityIter V g n (t,x)) ≤ (T*C)*(∑' n, duhamelIter V n (t,x)) := by
  have hsum := hs.mul_left (T*C)
  have hcmp := fun n => velocityIter_comparison V g hV hg hV0 C hC hG T n t x ht
  have hv := Summable.of_nonneg_of_le (fun n => (hcmp n).1) (fun n => (hcmp n).2) hsum
  refine ⟨hv,?_⟩
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n => (hcmp n).2) hv hsum

#print axioms BCCCloud.velocityIter_comparison
#print axioms BCCCloud.velocity_sum_comparison
theorem actual_velocity_displacement_series (V g : R3 → ℝ) (hV : Continuous V)
    (hg : Continuous g) (M C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hVM : ∀ x, 0 ≤ V x ∧ V x ≤ M) (hG : ∀ x, 0 ≤ g x ∧ g x ≤ C)
    (T t : ℝ) (x : R3) (ht : t ∈ Set.Icc 0 T) :
    Summable (fun n => velocityIter V g n (t,x)) ∧
      (∑' n, velocityIter V g n (t,x)) ≤ (T*C)*(∑' n, duhamelIter V n (t,x)) :=
  velocity_sum_comparison V g hV hg (fun x => (hVM x).1) C hC hG T t x ht
    (duhamelIter_summable V hV M hM hVM t x ht.1)

theorem chart_unit {p : ℝ × ℝ} (hz : p.1 ∈ Set.Icc (-1:ℝ) 1) : ‖chart p‖ = 1 := by
  have hz' : 0 ≤ 1-p.1^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ p.1+1 by linarith [hz.1])]
  have hsq : ‖chart p‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change ‖Real.sqrt (1-p.1^2)*Real.cos p.2‖^2 +
      ‖Real.sqrt (1-p.1^2)*Real.sin p.2‖^2 + ‖p.1‖^2 = 1
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hz']
    nlinarith [congrArg (fun x : ℝ => (1-p.1^2)*x) (Real.sin_sq_add_cos_sq p.2)]
  nlinarith [norm_nonneg (chart p)]

theorem param_ae_rect : ∀ᵐ p ∂param, p ∈ rect := by
  rw [ae_iff, param, Measure.smul_apply]
  change (ENNReal.ofReal (4*Real.pi))⁻¹ • (volume.restrict rect) rectᶜ = 0
  have hm : MeasurableSet rect := measurableSet_Icc.prod measurableSet_Icc
  rw [Measure.restrict_apply hm.compl, Set.compl_inter_self, measure_empty, smul_zero]

noncomputable def kernel (r : ℝ) (x : R3) : Measure R3 :=
  ENNReal.ofReal r • Measure.map (jump r x) param

theorem kernel_mass (r : ℝ) (x : R3) : kernel r x Set.univ = ENNReal.ofReal r := by
  rw [kernel, Measure.smul_apply, Measure.map_apply (jump_continuous r x).measurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ]
  simp

theorem kernel_support (r : ℝ) (x : R3) (hr : 0 ≤ r) :
    ∀ᵐ y ∂kernel r x, dist y x = r := by
  have hmap : ∀ᵐ y ∂Measure.map (jump r x) param, dist y x = r := by
    rw [ae_map_iff (jump_continuous r x).measurable.aemeasurable]
    · filter_upwards [param_ae_rect] with p hp
      simp [jump, dist_eq_norm, add_sub_cancel_left, norm_smul, chart_unit hp.1, Real.norm_of_nonneg hr]
    · exact measurableSet_eq_fun (continuous_id.dist continuous_const).measurable measurable_const
  rw [kernel, ae_iff, Measure.smul_apply, (ae_iff.mp hmap), smul_zero]

theorem kernel_integral (r : ℝ) (x : R3) (hr : 0 ≤ r) (f : R3 → ℝ) (hf : Measurable f) :
    (∫ y, f y ∂kernel r x) = r*(∫ p, f (jump r x p) ∂param) := by
  rw [kernel, integral_smul_measure, ENNReal.toReal_ofReal hr, smul_eq_mul,
    integral_map (jump_continuous r x).measurable.aemeasurable hf.aestronglyMeasurable]

/-- The spacetime integral is genuinely against the radius-r sphere kernel, not
merely an uninterpreted kernel axiom. -/
theorem duhamel_kernel_identity (V : R3 → ℝ) (f : ℝ × R3 → ℝ) (t : ℝ) (x : R3)
    (ht : 0 ≤ t) (hV : Continuous V) (hf : Continuous f) :
    duhamel V f (t,x) = ∫ s in (0:ℝ)..t, ∫ y, V y*f (s,y) ∂kernel (t-s) x := by
  unfold duhamel
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht] at hs
  have hm : Measurable (fun y : R3 => V y*f (s,y)) :=
    (hV.mul (hf.comp (continuous_const.prodMk continuous_id))).measurable
  change integrand V f ((t,x),s) = ∫ y, V y*f (s,y) ∂kernel (t-s) x
  rw [kernel_integral _ _ (sub_nonneg.mpr hs.2) _ hm]
  rfl

#print axioms BCCCloud.actual_velocity_displacement_series
#print axioms BCCCloud.kernel_mass
#print axioms BCCCloud.kernel_support
#print axioms BCCCloud.duhamel_kernel_identity
end BCCCloud

open MeasureTheory ENNReal
open scoped Topology Interval
namespace BCCCloud

open Filter

/-- Additivity on actual continuous spacetime functions. All integrability
obligations are discharged from compact spherical and finite-time integrations. -/
theorem duhamel_sub (V : R3 → ℝ) (f g : ℝ × R3 → ℝ)
    (hV : Continuous V) (hf : Continuous f) (hg : Continuous g) (tx : ℝ × R3) :
    duhamel V (fun z => f z-g z) tx = duhamel V f tx-duhamel V g tx := by
  unfold duhamel
  have htx : Continuous (fun s : ℝ => (tx,s)) := continuous_const.prodMk continuous_id
  have hi₁ : IntervalIntegrable (fun s => integrand V f (tx,s)) volume 0 tx.1 := ((integrand_continuous V f hV hf).comp htx).intervalIntegrable (μ := volume) 0 tx.1
  have hi₂ : IntervalIntegrable (fun s => integrand V g (tx,s)) volume 0 tx.1 := ((integrand_continuous V g hV hg).comp htx).intervalIntegrable (μ := volume) 0 tx.1
  rw [← intervalIntegral.integral_sub hi₁ hi₂]
  congr 1
  funext s
  simp only [integrand, mul_sub]
  have hJ := jump_continuous (tx.1-s) tx.2
  have h₁ : Integrable (fun p => V (jump (tx.1-s) tx.2 p)*f (s,jump (tx.1-s) tx.2 p)) param := integrable_param ((hV.comp hJ).mul (hf.comp (continuous_const.prodMk hJ)))
  have h₂ : Integrable (fun p => V (jump (tx.1-s) tx.2 p)*g (s,jump (tx.1-s) tx.2 p)) param := integrable_param ((hV.comp hJ).mul (hg.comp (continuous_const.prodMk hJ)))
  rw [integral_sub h₁ h₂]
  ring

/-- Uniqueness of concrete Kirchhoff mild solutions with the same free source
on a full finite time slab and uniform bound on the difference. No spectral
assumption, abstract positivity axiom, or small-time restriction. -/
theorem bounded_mild_uniqueness_on_slab (V : R3 → ℝ) (f g source : ℝ × R3 → ℝ)
    (hV : Continuous V) (hf : Continuous f) (hg : Continuous g)
    (M C T : ℝ) (hM : 0 ≤ M) (_hC : 0 ≤ C)
    (hVM : ∀ x, 0 ≤ V x ∧ V x ≤ M)
    (hbd : ∀ t ∈ Set.Icc 0 T, ∀ x, |f (t,x)-g (t,x)| ≤ C)
    (hfm : ∀ t ∈ Set.Icc 0 T, ∀ x, f (t,x) = source (t,x)+duhamel V f (t,x))
    (hgm : ∀ t ∈ Set.Icc 0 T, ∀ x, g (t,x) = source (t,x)+duhamel V g (t,x)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, f (t,x)=g (t,x) := by
  let d : ℝ × R3 → ℝ := fun z => f z - g z
  have hd : Continuous d := hf.sub hg
  have hV0 : ∀ x, 0 ≤ V x := fun x => (hVM x).1
  have hDm : ∀ t ∈ Set.Icc 0 T, ∀ x, d (t,x) = duhamel V d (t,x) := by
    intro t ht x
    dsimp [d]
    rw [duhamel_sub V f g hV hf hg, hfm t ht x, hgm t ht x]
    ring
  have hI : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, ∀ x,
      -(C*duhamelIter V n (t,x)) ≤ d (t,x) ∧
        d (t,x) ≤ C*duhamelIter V n (t,x) := by
    intro n
    induction n with
    | zero => intro t ht x; simpa [d, duhamelIter] using (abs_le.mp (hbd t ht x))
    | succ n ih =>
      intro t ht x
      have hc := duhamelIter_continuous V hV n
      change -(C*duhamel V (duhamelIter V n) (t,x)) ≤ d (t,x) ∧
        d (t,x) ≤ C*duhamel V (duhamelIter V n) (t,x)
      rw [hDm t ht x]
      constructor
      · rw [← neg_mul, ← duhamel_mul_const V _ (-C)]
        exact duhamel_mono_on V (fun z => (-C)*duhamelIter V n z) d
          hV hV0 (continuous_const.mul hc) hd t x ht.1
          (fun s hs y => by simpa [neg_mul] using (ih s ⟨hs.1,hs.2.trans ht.2⟩ y).1)
      · rw [← duhamel_mul_const V _ C]
        exact duhamel_mono_on V d (fun z => C*duhamelIter V n z) hV hV0 hd
          (continuous_const.mul hc) t x ht.1
          (fun s hs y => (ih s ⟨hs.1,hs.2.trans ht.2⟩ y).2)
  intro t ht x
  have hz : Tendsto (fun n => duhamelIter V n (t,x)) atTop (𝓝 0) :=
    (duhamelIter_summable V hV M hM hVM t x ht.1).tendsto_atTop_zero
  have hc : Tendsto (fun n => C*duhamelIter V n (t,x)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hz (a := C)
  have hcn : Tendsto (fun n => -(C*duhamelIter V n (t,x))) atTop (𝓝 0) := by
    simpa using hc.neg
  have hw₁ : 0 ≤ d (t,x) := le_of_tendsto hcn (Eventually.of_forall (fun n => (hI n t ht x).1))
  have hw₂ : d (t,x) ≤ 0 := ge_of_tendsto hc (Eventually.of_forall (fun n => (hI n t ht x).2))
  dsimp [d] at hw₁ hw₂
  linarith

#print axioms BCCCloud.duhamel_sub
#print axioms BCCCloud.bounded_mild_uniqueness_on_slab

/- Dominated-convergence closure of the concrete 3D Duhamel operator on
one finite time slab. The integration sample is the normalized chart law. -/
set_option maxHeartbeats 1500000 in
theorem duhamel_tendsto_of_slab (V : R3 → ℝ) (F : ℕ → ℝ × R3 → ℝ)
    (f : ℝ × R3 → ℝ) (hV : Continuous V) (hF : ∀ n, Continuous (F n))
    (M B t : ℝ) (x : R3) (ht : 0 ≤ t) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hVM : ∀ y, ‖V y‖ ≤ M)
    (hb : ∀ n s, s ∈ Set.Icc 0 t → ∀ y, ‖F n (s,y)‖ ≤ B)
    (hlim : ∀ s ∈ Set.Icc 0 t, ∀ y, Tendsto (fun n => F n (s,y)) atTop (𝓝 (f (s,y)))) :
    Tendsto (fun n => duhamel V (F n) (t,x)) atTop (𝓝 (duhamel V f (t,x))) := by
  unfold duhamel
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => t*M*B)
  · exact Eventually.of_forall (fun n =>
      ((integrand_continuous V (F n) hV (hF n)).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le ht] at hs
    have hs' : s ∈ Set.Icc (0:ℝ) t := ⟨hs.1.le,hs.2⟩
    change ‖(t-s)*(∫ p, V (jump (t-s) x p)*F n (s,jump (t-s) x p) ∂param)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
    have hJ := jump_continuous (t-s) x
    have hFint : Integrable (fun p => V (jump (t-s) x p)*F n (s,jump (t-s) x p)) param :=
      integrable_param ((hV.comp hJ).mul ((hF n).comp (continuous_const.prodMk hJ)))
    have hIntBound : ‖∫ p, V (jump (t-s) x p)*F n (s,jump (t-s) x p) ∂param‖ ≤ M*B := by
      apply (norm_integral_le_integral_norm _).trans
      have h := integral_mono hFint.norm (integrable_const (M*B))
        (fun p => by
          rw [norm_mul]
          exact mul_le_mul (hVM _) (hb n s hs' _) (norm_nonneg _) hM)
      simpa using h
    calc
      _ ≤ (t-s)*(M*B) := mul_le_mul_of_nonneg_left hIntBound (sub_nonneg.mpr hs.2)
      _ ≤ t*M*B := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith [hs.1]) (mul_nonneg hM hB)
  · exact continuous_const.intervalIntegrable _ _
  · apply Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le ht] at hs
    have hs' : s ∈ Set.Icc (0:ℝ) t := ⟨hs.1.le,hs.2⟩
    have hJ := jump_continuous (t-s) x
    have hc : Tendsto
        (fun n => ∫ p, V (jump (t-s) x p)*F n (s,jump (t-s) x p) ∂param) atTop
        (𝓝 (∫ p, V (jump (t-s) x p)*f (s,jump (t-s) x p) ∂param)) := by
      apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => M*B)
      · exact Eventually.of_forall (fun n => ((hV.comp hJ).mul
          ((hF n).comp (continuous_const.prodMk hJ))).aestronglyMeasurable)
      · exact Eventually.of_forall (fun n => Eventually.of_forall (fun p => by
          rw [norm_mul]
          exact mul_le_mul (hVM _) (hb n s hs' _) (norm_nonneg _) hM))
      · exact integrable_const _
      · exact Eventually.of_forall (fun p => tendsto_const_nhds.mul (hlim s hs' _))
    exact tendsto_const_nhds.mul hc

#print axioms BCCCloud.duhamel_tendsto_of_slab

theorem duhamel_sum_range (V : R3 → ℝ) (F : ℕ → ℝ × R3 → ℝ)
    (hV : Continuous V) (hF : ∀ n, Continuous (F n)) (n : ℕ) (tx : ℝ × R3) :
    duhamel V (fun z => ∑ i ∈ Finset.range n, F i z) tx =
      ∑ i ∈ Finset.range n, duhamel V (F i) tx := by
  unfold duhamel
  have htx : Continuous (fun s : ℝ => (tx,s)) := continuous_const.prodMk continuous_id
  have hts : ∀ i ∈ Finset.range n, IntervalIntegrable (fun s => integrand V (F i) (tx,s)) volume 0 tx.1 :=
    fun i _ => ((integrand_continuous V (F i) hV (hF i)).comp htx).intervalIntegrable 0 tx.1
  rw [← intervalIntegral.integral_finset_sum hts]
  congr 1
  funext s
  have hJ := jump_continuous (tx.1-s) tx.2
  simp only [integrand, ← Finset.mul_sum]
  congr 1
  have hq : ∀ i ∈ Finset.range n,
      Integrable (fun p => V (jump (tx.1-s) tx.2 p)*F i (s,jump (tx.1-s) tx.2 p)) param :=
    fun i _ => integrable_param ((hV.comp hJ).mul ((hF i).comp (continuous_const.prodMk hJ)))
  rw [← integral_finset_sum _ hq]
  congr 1
  funext p
  rw [Finset.mul_sum]

noncomputable def displacement (V : R3 → ℝ) (tx : ℝ × R3) : ℝ :=
  ∑' n : ℕ, duhamelIter V n tx

/- The exact spherical iteration series solves the actual deterministic
Kirchhoff mild equation with unit displacement and zero initial velocity. -/
set_option maxHeartbeats 1500000 in
theorem displacement_mild (V : R3 → ℝ) (hV : Continuous V) (M : ℝ) (hM : 0 ≤ M)
    (hVM : ∀ y, 0 ≤ V y ∧ V y ≤ M) (t : ℝ) (x : R3) (ht : 0 ≤ t) :
    displacement V (t,x) = 1+duhamel V (displacement V) (t,x) := by
  let A : ℕ → ℝ := fun n => M^n*t^(2*n)/((2*n).factorial:ℝ)
  have hA0 (n : ℕ) : 0 ≤ A n := by dsimp [A]; positivity
  have hAsum : Summable A := by
    have hh := (Real.summable_pow_div_factorial (Real.sqrt M*t)).comp_injective
      (show Function.Injective (fun n : ℕ => 2*n) from fun a b hab => by dsimp at hab; omega)
    convert hh using 1
    funext n
    dsimp [A,Function.comp_def]
    rw [mul_pow, pow_mul (Real.sqrt M), Real.sq_sqrt hM]
  let B := ∑' n : ℕ, A n
  have hB : 0 ≤ B := tsum_nonneg hA0
  let P (n : ℕ) (tx : ℝ × R3) := ∑ i ∈ Finset.range n, duhamelIter V i tx
  have hP : ∀ n, Continuous (P n) := fun n =>
    continuous_finset_sum _ (fun i _ => duhamelIter_continuous V hV i)
  have hb : ∀ n s, s ∈ Set.Icc 0 t → ∀ y, ‖P n (s,y)‖ ≤ B := by
    intro n s hs y
    have hn i := duhamelIter_factorial V hV M hM hVM i s y hs.1
    have hP0 : 0 ≤ P n (s,y) := Finset.sum_nonneg (fun i _ => (hn i).1)
    rw [Real.norm_eq_abs, abs_of_nonneg hP0]
    calc
      _ ≤ ∑ i ∈ Finset.range n, A i := Finset.sum_le_sum (fun i _ => (hn i).2.trans (by
        dsimp [A]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hs.1 hs.2 _) (by positivity)) (by positivity)))
      _ ≤ B := hAsum.sum_le_tsum _ (fun i _ => hA0 i)
  have hD := duhamel_tendsto_of_slab V P (displacement V) hV hP M B t x ht hM hB
    (fun y => by simpa [Real.norm_of_nonneg (hVM y).1] using (hVM y).2) hb
    (fun s hs y => (duhamelIter_summable V hV M hM hVM s y hs.1).hasSum.tendsto_sum_nat)
  have h₁ := duhamelIter_summable V hV M hM hVM t x ht
  have h₂ := ((summable_nat_add_iff 1).2 h₁).hasSum.tendsto_sum_nat
  have hEq : (fun n => duhamel V (P n) (t,x)) =
      fun n => ∑ i ∈ Finset.range n, duhamelIter V (i+1) (t,x) := by
    funext n
    exact duhamel_sum_range V (duhamelIter V) hV (duhamelIter_continuous V hV) n (t,x)
  rw [hEq] at hD
  have hUniq := tendsto_nhds_unique hD h₂
  rw [displacement, h₁.tsum_eq_zero_add, hUniq]
  rfl

#print axioms BCCCloud.displacement_mild

/-- The deterministic displacement is continuous up to time zero on every
finite slab and bounded all across the spatial domain there. -/
theorem displacement_continuous_bounded_slab (V : R3 → ℝ) (hV : Continuous V)
    (M : ℝ) (hM : 0 ≤ M) (hVM : ∀ y, 0 ≤ V y ∧ V y ≤ M) (T : ℝ) :
    ContinuousOn (displacement V) {tx : ℝ × R3 | tx.1 ∈ Set.Icc 0 T} ∧
      ∃ B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ displacement V (t,x) ∧ displacement V (t,x) ≤ B := by
  let A : ℕ → ℝ := fun n => M^n*T^(2*n)/((2*n).factorial:ℝ)
  have hs : Summable A := by
    have hh := (Real.summable_pow_div_factorial (Real.sqrt M*T)).comp_injective
      (show Function.Injective (fun n : ℕ => 2*n) from fun a b hab => by dsimp at hab; omega)
    convert hh using 1
    funext n
    dsimp [A,Function.comp_def]
    rw [mul_pow, pow_mul (Real.sqrt M), Real.sq_sqrt hM]
  have hn : ∀ n (tx : ℝ × R3), tx.1 ∈ Set.Icc 0 T → ‖duhamelIter V n tx‖ ≤ A n := by
    intro n tx ht
    obtain ⟨h₀,hB⟩ := duhamelIter_factorial V hV M hM hVM n tx.1 tx.2 ht.1
    rw [Real.norm_of_nonneg h₀]
    exact hB.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.1 ht.2 _) (by positivity)) (by positivity))
  constructor
  · exact continuousOn_tsum (fun n => (duhamelIter_continuous V hV n).continuousOn) hs
      (fun n tx ht => hn n tx ht)
  · refine ⟨∑' n, A n,fun t ht x => ⟨?_,?_⟩⟩
    · exact tsum_nonneg (fun n => (duhamelIter_factorial V hV M hM hVM n t x ht.1).1)
    · exact Summable.tsum_le_tsum (fun n => (le_abs_self _).trans (hn n (t,x) ht))
        (duhamelIter_summable V hV M hM hVM t x ht.1) hs

#print axioms BCCCloud.displacement_continuous_bounded_slab

theorem duhamel_eq_of_eq_time_slab (V : R3 → ℝ) (f g : ℝ × R3 → ℝ)
    (t : ℝ) (x : R3) (ht : 0 ≤ t) (h : ∀ s ∈ Set.Icc 0 t, ∀ y, f (s,y)=g (s,y)) :
    duhamel V f (t,x) = duhamel V g (t,x) := by
  unfold duhamel
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht] at hs
  change (t-s)*(∫ p, V (jump (t-s) x p)*f (s,jump (t-s) x p) ∂param) =
    (t-s)*(∫ p, V (jump (t-s) x p)*g (s,jump (t-s) x p) ∂param)
  congr 1
  exact integral_congr_ae (Eventually.of_forall (fun p => by
    dsimp only
    rw [h s hs]))

noncomputable def clampSlab (T : ℝ) (tx : ℝ × R3) : ℝ × R3 :=
  (min T (max 0 tx.1),tx.2)

theorem clampSlab_continuous (T : ℝ) : Continuous (clampSlab T) := by unfold clampSlab; fun_prop

theorem clampSlab_mem (T : ℝ) (hT : 0 ≤ T) (tx : ℝ × R3) :
    (clampSlab T tx).1 ∈ Set.Icc 0 T := by
  exact ⟨le_min hT (le_max_left _ _),min_le_left _ _⟩

theorem clampSlab_eq (T : ℝ) {tx : ℝ × R3} (ht : tx.1 ∈ Set.Icc 0 T) :
    clampSlab T tx = tx := by
  obtain ⟨t,x⟩ := tx
  simp [clampSlab, max_eq_right ht.1, min_eq_right ht.2]

set_option maxHeartbeats 1500000 in
theorem bounded_mild_uniqueness_continuousOn (V : R3 → ℝ) (f g source : ℝ × R3 → ℝ)
    (hV : Continuous V) (M C T : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hVM : ∀ x, 0 ≤ V x ∧ V x ≤ M)
    (hf : ContinuousOn f {tx : ℝ × R3 | tx.1 ∈ Set.Icc 0 T})
    (hg : ContinuousOn g {tx : ℝ × R3 | tx.1 ∈ Set.Icc 0 T})
    (hbd : ∀ t ∈ Set.Icc 0 T, ∀ x, |f (t,x)-g (t,x)| ≤ C)
    (hfm : ∀ t ∈ Set.Icc 0 T, ∀ x, f (t,x) = source (t,x)+duhamel V f (t,x))
    (hgm : ∀ t ∈ Set.Icc 0 T, ∀ x, g (t,x) = source (t,x)+duhamel V g (t,x)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, f (t,x)=g (t,x) := by
  let F := f ∘ clampSlab T
  let G := g ∘ clampSlab T
  have hF : Continuous F := hf.comp_continuous (clampSlab_continuous T) (clampSlab_mem T hT)
  have hG : Continuous G := hg.comp_continuous (clampSlab_continuous T) (clampSlab_mem T hT)
  have hF' : ∀ t ∈ Set.Icc 0 T, ∀ x, F (t,x) = f (t,x) :=
    fun t ht x => congrArg f (clampSlab_eq T (tx := (t,x)) ht)
  have hG' : ∀ t ∈ Set.Icc 0 T, ∀ x, G (t,x) = g (t,x) :=
    fun t ht x => congrArg g (clampSlab_eq T (tx := (t,x)) ht)
  have hB : ∀ t ∈ Set.Icc 0 T, ∀ x, |F (t,x)-G (t,x)| ≤ C := by
    intro t ht x
    rw [hF' t ht x,hG' t ht x]
    exact hbd t ht x
  have hF0 : ∀ t ∈ Set.Icc 0 T, ∀ x, F (t,x) = source (t,x)+duhamel V F (t,x) := by
    intro t ht x
    rw [hF' t ht x,duhamel_eq_of_eq_time_slab V F f t x ht.1
      (fun s hs => hF' s ⟨hs.1,hs.2.trans ht.2⟩)]
    exact hfm t ht x
  have hG0 : ∀ t ∈ Set.Icc 0 T, ∀ x, G (t,x) = source (t,x)+duhamel V G (t,x) := by
    intro t ht x
    rw [hG' t ht x,duhamel_eq_of_eq_time_slab V G g t x ht.1
      (fun s hs => hG' s ⟨hs.1,hs.2.trans ht.2⟩)]
    exact hgm t ht x
  intro t ht x
  rw [← hF' t ht x,← hG' t ht x]
  exact bounded_mild_uniqueness_on_slab V F G source hV hF hG M C T hM hC hVM hB hF0 hG0 t ht x

#print axioms BCCCloud.bounded_mild_uniqueness_continuousOn

/-- The concrete Kirchhoff displacement on a finite slab is the unique
continuous, uniformly bounded mild solution in the stated domain. -/
theorem displacement_is_unique_mild (V : R3 → ℝ) (hV : Continuous V) (M T : ℝ)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hVM : ∀ y, 0 ≤ V y ∧ V y ≤ M)
    (f : ℝ × R3 → ℝ) (hf : ContinuousOn f {tx : ℝ × R3 | tx.1 ∈ Set.Icc 0 T})
    (C : ℝ) (hC : 0 ≤ C) (hbd : ∀ t ∈ Set.Icc 0 T, ∀ x, |f (t,x)| ≤ C)
    (hm : ∀ t ∈ Set.Icc 0 T, ∀ x, f (t,x) = 1+duhamel V f (t,x)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, f (t,x)=displacement V (t,x) := by
  obtain ⟨hcont,B,hB⟩ := displacement_continuous_bounded_slab V hV M hM hVM T
  have hB0 : 0 ≤ B := (hB 0 ⟨le_rfl,hT⟩ 0).1.trans (hB 0 ⟨le_rfl,hT⟩ 0).2
  apply bounded_mild_uniqueness_continuousOn V f (displacement V) (fun _ => 1)
    hV M (C+B) T hM (add_nonneg hC hB0) hT hVM hf hcont
  · intro t ht x
    have h := abs_sub (f (t,x)) (displacement V (t,x))
    rw [abs_of_nonneg (hB t ht x).1] at h
    exact h.trans (add_le_add (hbd t ht x) (hB t ht x).2)
  · exact hm
  · intro t ht x
    exact displacement_mild V hV M hM hVM t x ht.1

#print axioms BCCCloud.displacement_is_unique_mild

end BCCCloud
