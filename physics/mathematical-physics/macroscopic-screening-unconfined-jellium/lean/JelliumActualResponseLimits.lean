/-
The original symmetric energy quotient and the simultaneous weak density
limit. The state type depends on the droplet index: particle number is
not held fixed as R grows. No derivative at fixed R is asserted.
-/
import JelliumActualConductorResponseScales

open Set Filter MeasureTheory
open scoped Topology

noncomputable section
namespace JelliumGroundResponse

def symmetricEnergyQuotient {U : Type*} (q : U → ℝ) (n : U → Measure Space)
    (R : ℝ) (F G : Space → ℝ) (t : ℝ) : ℝ :=
  let E := groundInf q n (scaleProfile R F) (scaleProfile R G)
  (E t 0+E (-t) 0-2*E 0 0)/(R^3*t^2)

private theorem envelope_div_square {R C a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    (2*sheetEnvelope R C a)/a^2 =
      2*C*(1/(R*a)+1/Real.sqrt (R*a)) := by
  have hsR := (Real.sqrt_pos.2 hR).ne'
  have hsa := (Real.sqrt_pos.2 ha).ne'
  have h1 : a/R/a^2 = 1/(R*a) := by
    field_simp [hR.ne',ha.ne'] <;> ring
  have h2 : a*Real.sqrt a/Real.sqrt R/a^2 = 1/Real.sqrt (R*a) := by
    rw [Real.sqrt_mul hR.le]
    calc
      _ = (Real.sqrt a)^2*Real.sqrt a/Real.sqrt R/((Real.sqrt a)^2)^2 := by
        rw [Real.sq_sqrt ha.le]
      _ = _ := by field_simp [hsR,hsa] <;> ring
  calc
    _ = 2*C*(a/R/a^2+a*Real.sqrt a/Real.sqrt R/a^2) := by
      unfold sheetEnvelope
      ring
    _ = _ := by rw [h1,h2]

theorem actual_symmetric_energy_rate {U : Type*} (q : U → ℝ) (n : U → Measure Space)
    (R : ℝ) (hR : 0 < R) (F G : Space → ℝ) (b : Measure Space) (A B : Space → Space)
    (t C : ℝ) (ht : t ≠ 0)
    (hP : |centered q n R F G b t 0-conductorQuadratic A B t 0| ≤ sheetEnvelope R C |t|)
    (hM : |centered q n R F G b (-t) 0-conductorQuadratic A B (-t) 0| ≤ sheetEnvelope R C |t|) :
    |symmetricEnergyQuotient q n R F G t+dirichletPair A A/(4*Real.pi)| ≤
      2*C*(1/(R* |t|)+1/Real.sqrt (R* |t|)) := by
  let dP := centered q n R F G b t 0-conductorQuadratic A B t 0
  let dM := centered q n R F G b (-t) 0-conductorQuadratic A B (-t) 0
  let k := dirichletPair A A/(4*Real.pi)
  let w := sheetEnvelope R C |t|
  have hSum : |dP+dM| ≤ 2*w := by
    change |dP| ≤ w at hP
    change |dM| ≤ w at hM
    have hp := abs_le.mp hP
    have hm := abs_le.mp hM
    exact abs_le.2 ⟨by linarith only [hp.1,hm.1],by linarith only [hp.2,hm.2]⟩
  have hQ := actual_single_profile_centered_coefficient A B t
  have hD : dP+dM = centered q n R F G b t 0+centered q n R F G b (-t) 0+t^2*k := by
    dsimp only [dP,dM,k]
    linarith only [hQ]
  have hEqual : symmetricEnergyQuotient q n R F G t+k = (dP+dM)/t^2 := by
    rw [hD]
    unfold symmetricEnergyQuotient centered
    dsimp only
    field_simp [hR.ne',ht] <;> ring
  have hPos : 0 < t^2 := by simpa only [sq_abs t] using pow_pos (abs_pos.2 ht) 2
  rw [show dirichletPair A A/(4*Real.pi) = k from rfl,hEqual,abs_div,abs_of_pos hPos]
  refine (div_le_div_of_nonneg_right hSum hPos.le).trans_eq ?_
  rw [← sq_abs t]
  exact envelope_div_square hR (abs_pos.2 ht)

private theorem sqrt_to_atTop {ι : Type*} {l : Filter ι} {p : ι → ℝ}
    (h : Tendsto p l atTop) : Tendsto (fun i => Real.sqrt (p i)) l atTop := by
  refine tendsto_atTop.2 fun a => ((tendsto_atTop.1 h) (a^2)).mono fun i hi => ?_
  exact (le_abs_self a).trans (by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hi)

private theorem squeeze_abs_to_zero {ι : Type*} {l : Filter ι} {r d : ι → ℝ}
    (h : Tendsto r l (𝓝 0)) (hb : ∀ᶠ i in l, |d i| ≤ r i) :
    Tendsto d l (𝓝 0) := by
  have hneg : Tendsto (fun i => -r i) l (𝓝 0) := by simpa only [neg_zero] using h.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg h
    (hb.mono fun _ hi => (abs_le.mp hi).1) (hb.mono fun _ hi => (abs_le.mp hi).2)

/-- The symmetric energy coefficient in the original order of limits.
The even quotient also works for bounded fields not tending to zero
whenever the same true envelope is supplied. -/
theorem actual_symmetric_energy_limit {ι : Type*} (l : Filter ι) (U : ι → Type*)
    (q : ∀ i, U i → ℝ) (n : ∀ i, U i → Measure Space) (b : ι → Measure Space)
    (R t : ι → ℝ) (F G : Space → ℝ) (A B : Space → Space) (C : ℝ)
    (hR : ∀ᶠ i in l, 0 < R i)
    (hLarge : Tendsto (fun i => R i* |t i|) l atTop)
    (hP : ∀ᶠ i in l,
      |centered (q i) (n i) (R i) F G (b i) (t i) 0-conductorQuadratic A B (t i) 0| ≤
        sheetEnvelope (R i) C |t i|)
    (hM : ∀ᶠ i in l,
      |centered (q i) (n i) (R i) F G (b i) (-t i) 0-conductorQuadratic A B (-t i) 0| ≤
        sheetEnvelope (R i) C |t i|) :
    Tendsto (fun i => symmetricEnergyQuotient (q i) (n i) (R i) F G (t i)) l
      (𝓝 (-(dirichletPair A A/(4*Real.pi)))) := by
  let k := dirichletPair A A/(4*Real.pi)
  have h1 : ∀ᶠ i in l, 1 ≤ R i* |t i| := (tendsto_atTop.1 hLarge) 1
  have ht : ∀ᶠ i in l, t i ≠ 0 := h1.mono fun i hi h0 => by
    simp only [h0,abs_zero,mul_zero] at hi
    norm_num at hi
  have hBound : ∀ᶠ i in l, |symmetricEnergyQuotient (q i) (n i) (R i) F G (t i)+k| ≤
      2*C*(1/(R i* |t i|)+1/Real.sqrt (R i* |t i|)) := by
    filter_upwards [hR,ht,hP,hM] with i hiR hit hiP hiM
    exact actual_symmetric_energy_rate (q i) (n i) (R i) hiR F G (b i) A B (t i) C hit hiP hiM
  have hS := sqrt_to_atTop hLarge
  have hA := hLarge.const_div_atTop (1:ℝ)
  have hB := hS.const_div_atTop (1:ℝ)
  have hUpper : Tendsto (fun i => 2*C*(1/(R i* |t i|)+1/Real.sqrt (R i* |t i|))) l (𝓝 0) := by
    have hc : Tendsto (fun _ : ι => 2*C) l (𝓝 (2*C)) := tendsto_const_nhds
    simpa only [add_zero,mul_zero] using hc.mul (hA.add hB)
  have hZero := squeeze_abs_to_zero hUpper hBound
  have hk : Tendsto (fun _ : ι => k) l (𝓝 k) := tendsto_const_nhds
  have hShift := hZero.sub hk
  simpa only [add_sub_cancel_right,zero_sub] using hShift

/-- The signed weak response error is o(|t|) along the droplet sequence.
A minimizing state is chosen independently at each index, with no
uniqueness, spectral gap, or selection continuity assumption. -/
theorem actual_joint_weak_response_limit {ι : Type*} (l : Filter ι)
    (U : ι → Type*) (q : ∀ i, U i → ℝ) (n : ∀ i, U i → Measure Space)
    (u : ∀ i, U i) (b : ι → Measure Space) (R t : ι → ℝ)
    (F G : Space → ℝ) (A B : Space → Space) (C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ᶠ i in l, 0 < R i) (hLarge : Tendsto (fun i => R i* |t i|) l atTop)
    (hg : ∀ᶠ i in l,
      fieldForm (q i) (n i) (scaleProfile (R i) F) (scaleProfile (R i) G) (t i) 0 (u i) =
        groundInf (q i) (n i) (scaleProfile (R i) F) (scaleProfile (R i) G) (t i) 0)
    (hB : ∀ᶠ i in l, ∀ s, |s| ≤ |t i| →
      BddBelow (range (fieldForm (q i) (n i) (scaleProfile (R i) F)
        (scaleProfile (R i) G) (t i) s)))
    (hE : ∀ᶠ i in l, ∀ s, |s| ≤ |t i| →
      |centered (q i) (n i) (R i) F G (b i) (t i) s-conductorQuadratic A B (t i) s| ≤
        sheetEnvelope (R i) C (|t i| + |s|)) :
    Tendsto (fun i =>
      (weakResponse (R i) G (n i (u i)) (b i)-conductorSlope A B (t i)) / |t i|) l (𝓝 0) := by
  let k := |conductorCurvature B| + 4*C*(1+Real.sqrt 2)
  have h1 : ∀ᶠ i in l, 1 ≤ R i* |t i| := (tendsto_atTop.1 hLarge) 1
  have hBound : ∀ᶠ i in l,
      |((weakResponse (R i) G (n i (u i)) (b i)-conductorSlope A B (t i)) / |t i|)| ≤
        k/fourthRoot (R i* |t i|) := by
    filter_upwards [hR,h1,hg,hB,hE] with i hiR hiM hiG hiB hiE
    have hit : 0 < |t i| := by
      by_contra! hn
      have hz : |t i| = 0 := le_antisymm hn (abs_nonneg _)
      rw [hz,mul_zero] at hiM
      norm_num at hiM
    have hf := actual_joint_field_weak_screening (q i) (n i) (R i) hiR F G (b i)
      A B (t i) C hit hiM hC (u i) hiG hiB hiE
    have hz : 0 < fourthRoot (R i* |t i|) := zero_lt_one.trans_le (fourthRoot_ge_one hiM)
    rw [abs_div,abs_abs]
    refine (div_le_div_of_nonneg_right hf hit.le).trans_eq ?_
    change (|t i| * k/fourthRoot (R i* |t i|)) / |t i| = _
    field_simp [hit.ne',hz.ne'] <;> ring
  have hZ : Tendsto (fun i => fourthRoot (R i* |t i|)) l atTop :=
    sqrt_to_atTop (sqrt_to_atTop hLarge)
  exact squeeze_abs_to_zero (hZ.const_div_atTop k) hBound

end JelliumGroundResponse

#print axioms JelliumGroundResponse.actual_symmetric_energy_rate
#print axioms JelliumGroundResponse.actual_symmetric_energy_limit
#print axioms JelliumGroundResponse.actual_joint_weak_response_limit
