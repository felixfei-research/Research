import MuellerDirichletCompare
import MuellerSpectralJensen
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace MuellerPair

variable {E : Type*} [MeasurableSpace E]

/-- The positivity calculation in the first/last thirds of the heat semigroup. -/
theorem actual_heat_pairing_sandwich (μ : Measure E) (K : E→E→ℝ≥0∞)
    (F A B : E→ℝ≥0∞) (ha hb : ℝ≥0∞)
    (hF : Measurable F) (hK : ∀ x, Measurable (K x))
    (hA : ∀ x,ha*F x≤A x) (hB : ∀ y,hb*F y≤B y)
    (haTop : ha≠⊤) (hbTop : hb≠⊤) :
    (ha*hb)*(∫⁻ x,∫⁻ y,F x*K x y*F y ∂μ ∂μ) ≤
      ∫⁻ x,∫⁻ y,A x*K x y*B y ∂μ ∂μ := by
  have hAB : ha*hb≠⊤ := ENNReal.mul_ne_top haTop hbTop
  rw [←lintegral_const_mul' _ _ hAB]
  apply lintegral_mono
  intro x
  dsimp only
  rw [←lintegral_const_mul' _ _ hAB]
  apply lintegral_mono
  intro y
  calc
    _ = (ha*F x)*K x y*(hb*F y) := by ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' (hA x) le_rfl) (hB y)

/-- The heat endpoint lower bound on the trial's fixed compact support gives pointwise
domination with the inverse of the physical trial amplitude. -/
theorem trial_end_domination {F A : E→ℝ≥0∞} {S : Set E} {M m : ℝ}
    (hM : 0<M) (hm : 0≤m) (hS : ∀ x ∉ S,F x=0)
    (hFn : ∀ x,F x≤ENNReal.ofReal M) (hA : ∀ x∈S,ENNReal.ofReal m≤A x) :
    ∀ x,ENNReal.ofReal (m/M)*F x≤A x := by
  intro x
  by_cases hx : x∈S
  · refine (mul_le_mul_left' (hFn x) _).trans ?_
    rw [←ENNReal.ofReal_mul (div_nonneg hm hM.le),div_mul_cancel₀ _ hM.ne']
    exact hA x hx
  · rw [hS x hx,mul_zero]
    exact zero_le _

/-- Convert the physical polynomial times exponential lower to impossibility of any
finite nonnegative observation. This is the terminal argument, not a spectral assumption. -/
theorem impossible_finite_hot_pair_bound {m c t : ℝ} (hm : 0<m) (hc : 0<c)
    (ht : 0<t) (d : ℝ) (Q : ℝ≥0∞) (hQ : Q≠⊤)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (m*(ε^d*Real.exp (c*t/(3*ε^2))))≤Q) : False := by
  have hD := AnnularDominance.endpoint_diverges hc ht d
  have hh : Tendsto (fun ε : ℝ => m*(ε^d*Real.exp (c*t/(3*ε^2)))) (𝓝[>] 0) atTop :=
    (tendsto_const_nhds_iff.mpr rfl : Tendsto (fun _ : ℝ => m) (𝓝[>] 0) (𝓝 m)).pos_mul_atTop hm hD
  obtain ⟨ε,he⟩ := (h.and (hh.eventually_ge_atTop (Q.toReal+1))).exists
  have h0 : 0≤Q.toReal+1 := by positivity
  have h1 := ENNReal.toReal_mono hQ he.1
  rw [ENNReal.toReal_ofReal (h0.trans he.2)] at h1
  linarith [he.2]

end MuellerPair
