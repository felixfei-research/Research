import EndoPrintedMain
import EndoWindowCount

open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected

open EndoSpray
local notation "vpos" => volume.restrict (Ioi (0:ℝ))

def roomWidth (s : Fin 3) : ℝ := (![1,3/2,5/4] : Fin 3→ℝ) s

def roomLower (s : Fin 3) (v : ℝ) : ℕ :=
  rectCount (Real.pi/roomWidth s) Real.pi v

def pairMixed (M : ℕ→Fin 3→ℝ→ℕ) (j : ℕ) (m : Bool) (v : ℝ) : ℝ :=
  if m then (M j 0 v : ℝ)+M j 1 v else 2*(M j 2 v : ℝ)

def pairExcess (M : ℕ→Fin 3→ℝ→ℕ) (p j : ℕ) (v : ℝ) : ℝ :=
  pairMixed M j (paperSignal p j) v - pairCount (paperSignal p j) v

theorem pairExcess_late_equal {M : ℕ→Fin 3→ℝ→ℕ} (p : ℕ)
    {j : ℕ} {v : ℝ} (he : ∀ s, M j s v=roomLower s v) : pairExcess M p j v=0 := by
  unfold pairExcess pairMixed pairCount
  split <;> simp [he,roomLower,roomWidth,count]

theorem pairExcess_bounds {M : ℕ→Fin 3→ℝ→ℕ} (p : ℕ) (C : ℝ)
    (hM : ∀ j s v, 0≤v → (roomLower s v:ℝ)≤M j s v ∧
        (M j s v:ℝ)-(roomLower s v:ℝ)≤C*(1+Real.sqrt v))
    (j : ℕ) (v : ℝ) (hv : 0≤v) : 0≤pairExcess M p j v ∧ pairExcess M p j v ≤ (2*C)*(1+Real.sqrt v) := by
  have h0 := hM j 0 v hv
  have h1 := hM j 1 v hv
  have h2 := hM j 2 v hv
  unfold pairExcess pairMixed pairCount
  cases (paperSignal p j)
  · simp only [Bool.false_eq_true,if_false]
    dsimp [roomLower,roomWidth,count] at h2
    simp only [count]
    constructor <;> linarith [h2.1,h2.2]
  · simp only [if_true]
    dsimp [roomLower,roomWidth,count] at h0 h1
    simp only [count]
    constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]

def truncatedExcess (M : ℕ→Fin 3→ℝ→ℕ) (p W j : ℕ) (v : ℝ) : ℝ :=
  if j<W then 0 else pairExcess M p j v

theorem truncated_step_dct {D : ℝ} (hd : 1<D) (hD : D<2) (p W : ℕ)
    (M : ℕ→Fin 3→ℝ→ℕ) (C b : ℝ) (hC : 0≤C) (hb : 0<b)
    (bounds : ∀ j v, 0≤v→0≤pairExcess M p j v ∧ pairExcess M p j v≤C*(1+Real.sqrt v))
    (ground : ∀ j≥W, ∀ v, 0≤v → v<b → pairExcess M p j v=0)
    (stable : ∀ (k : ℕ→ℕ) (v : ℕ→ℝ) (w : ℝ),
      Tendsto k atTop atTop → Tendsto v atTop (𝓝 w) → 0≤w → w∉badEnergies →
      ∀ᶠ n in atTop, pairExcess M p (k n) (v n)=0)
    (J : ℕ→ℝ) (hJ : ∀ n, 0<J n) (hInf : Tendsto J atTop atTop) :
    Tendsto (fun n => (∑' k, truncatedExcess M p W k ((J n)^(2/D)*paperScale D p k^2))/J n)
      atTop (𝓝 0) := by
  have hd0 : 0<D := by linarith
  have hExp : 0 < 2/D := by positivity
  have hpow := (tendsto_rpow_neg_atTop hExp).eventually (gt_mem_nhds hb)
  obtain ⟨T,hT⟩ := eventually_atTop.mp hpow
  let R := max T 1
  have hR : 0<R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let bound : ℝ→ℝ := (Ioc 0 R).indicator (fun t=>C*(1+t^(-1/D)))
  let f := fun n t => truncatedExcess M p W (cellIndex (J n) t) (paperEnergyAt D p (J n) t)
  have hcut (t : ℝ) (ht : R<t) : t^(-2/D)<b := by
    have h := hT t ((le_max_left T 1).trans ht.le)
    simpa [show -2/D= -(2/D) by ring] using h
  have hmeas (n : ℕ) : Measurable (f n) := by
    have hc : Measurable (cellIndex (J n)) :=
      (measurable_of_countable (fun n : ℕ => n-1)).comp
        (Nat.measurable_ceil.comp (measurable_const.mul measurable_id))
    have he : f n = cellStep (J n) (fun k=>truncatedExcess M p W k ((J n)^(2/D)*paperScale D p k^2)) := by
      funext t
      unfold f cellStep
      rw [paperEnergy_is_scaled p (hJ n)]
    rw [he]
    exact (measurable_of_countable (fun k : ℕ=>truncatedExcess M p W k ((J n)^(2/D)*paperScale D p k^2))).comp hc
  have hInt : Integrable bound vpos := by
    have hExp' : -1 < -1/D := (lt_div_iff₀ hd0).2 (by linarith)
    have hi : IntegrableOn (fun t : ℝ => t^(-1/D)) (Ioc 0 R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ:=volume) hR.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=R) hExp')
    have hf : IntegrableOn (fun t : ℝ => C*(1+t^(-1/D))) (Ioc 0 R) volume :=
      ((integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 R) volume).add hi).const_mul C
    exact (integrable_indicator_iff measurableSet_Ioc).2 hf |>.mono_measure Measure.restrict_le_self
  have hBound (n : ℕ) : ∀ᵐ t ∂vpos, ‖f n t‖≤bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0<t := ht
    have hv := paperEnergy_le (p:=p) hd0 (hJ n) ht0
    let i := cellIndex (J n) t
    let v := paperEnergyAt D p (J n) t
    change ‖truncatedExcess M p W i v‖ ≤ bound t
    by_cases hi : i<W
    · rw [truncatedExcess,if_pos hi,norm_zero]
      unfold bound
      by_cases hmem : t∈Ioc (0:ℝ) R <;> simp [hmem,mul_nonneg hC (by positivity : 0≤1+t^(-1/D))]
    rw [truncatedExcess, if_neg hi]
    by_cases htR : t≤R
    · have hs : Real.sqrt v≤t^(-1/D) := by
        have H := Real.sqrt_le_sqrt hv.2
        rwa [show Real.sqrt (t^(-2/D)) = (t^(-2/D))^(1/2:ℝ) from Real.sqrt_eq_rpow _, ←Real.rpow_mul ht0.le,show (-2/D)*(1/2)= -1/D by ring] at H
      rw [Real.norm_eq_abs,abs_of_nonneg (bounds i v hv.1).1]
      exact (bounds i v hv.1).2.trans (by
        rw [show bound t=C*(1+t^(-1/D)) from indicator_of_mem (show t∈Ioc (0:ℝ) R from ⟨ht0,htR⟩) _]
        exact mul_le_mul_of_nonneg_left (add_le_add_left hs _) hC)
    · rw [ground i (le_of_not_gt hi) v hv.1 (hv.2.trans_lt (hcut t (lt_of_not_ge htR))),norm_zero]
      simp [bound,htR]
  have hF : Tendsto (fun n => ∫ t,f n t ∂vpos) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂vpos)) := by
    apply tendsto_integral_filter_of_dominated_convergence bound
    · exact Eventually.of_forall fun n=>(hmeas n).aestronglyMeasurable
    · exact Eventually.of_forall hBound
    · exact hInt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi,bad_scaled_ae hd0] with t ht hbad
      have he := (paperEnergy_limit (D:=D) p ht).comp hInf
      have hi := (cellIndex_inf ht).comp hInf
      apply tendsto_const_nhds.congr'
      filter_upwards [stable (fun n=>cellIndex (J n) t) (fun n=>paperEnergyAt D p (J n) t) _
        hi he (Real.rpow_nonneg ht.le _) hbad] with n hn
      simp [f,truncatedExcess,hn]
  simp only [integral_zero] at hF
  apply hF.congr
  intro n
  let a := fun k=>truncatedExcess M p W k ((J n)^(2/D)*paperScale D p k^2)
  have hEq : f n = cellStep (J n) a := by
    funext t
    simp only [f,cellStep,a,paperEnergy_is_scaled p (hJ n)]
  have hi : IntegrableOn (cellStep (J n) a) (Ioi 0) :=
    hEq ▸ (hInt.mono' ((hmeas n).aestronglyMeasurable) (hBound n))
  rw [hEq,integral_step (hJ n) _ hi]

#print axioms truncated_step_dct
end EndoConnected
