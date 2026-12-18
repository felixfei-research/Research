import HairerCriticalClipped
import HairerMaxwellTransport
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Interval NNReal
namespace HairerCritical
set_option maxHeartbeats 1500000
open HairerObserve

noncomputable def critEps (N : ℕ) (R : ℝ) : ℝ := R^(-(1/(2*((N/2:ℕ):ℝ))))

noncomputable def endpoint {N : ℕ} (b : Bool) : Site N := if b then lastSite N else firstSite N

noncomputable def bathVelocity {N : ℕ} (R : ℝ) (y : ℝ→Site N→ℝ) (b : Bool) (t : ℝ) :=
  Real.sqrt R * y t (endpoint b)

theorem bathSquare_actual {N : ℕ} {R : ℝ} (hR : 0 ≤ R) (y : ℝ→Site N→ℝ) (t : ℝ) :
    bathSquare R (y t) = (bathVelocity R y false t)^2+(bathVelocity R y true t)^2 := by
  unfold bathSquare bathVelocity endpoint
  simp only [Bool.false_eq_true,if_false,if_true,mul_pow,Real.sq_sqrt hR]
  ring

theorem clip_add_le {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    min 1 (x+y) ≤ min 1 x + min 1 y := by
  by_cases h₁ : x≤1 <;> by_cases h₂ : y≤1
  · rw [min_eq_right h₁,min_eq_right h₂]
    exact min_le_right _ _
  · rw [min_eq_right h₁,min_eq_left (le_of_not_ge h₂)]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_left (le_of_not_ge h₁),min_eq_right h₂]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_left (le_of_not_ge h₁),min_eq_left (le_of_not_ge h₂)]
    exact (min_le_left _ _).trans (by norm_num)

theorem eventually_critical_clipped {N : ℕ} (hN : 0<N) (hn : 0<N/2) (k : ℝ) (hk : 1<k) :
    ∃ M ≥ (2:ℝ), ∃ η > (0:ℝ), ∀ R≥M, ∀ o : ScaledOrbit N k (critEps N R),
      scaledInitialEnergy k (critEps N R) (o.x 0) (o.y 0)=1-R⁻¹ →
      η≤clippedWindow R o.y := by
  obtain ⟨ρ,hρ,η,hη,h⟩ := norm_clip_uniform_on_critical_shell N hN hn k hk
  have hn' : 0 < ((N/2:ℕ):ℝ) := by exact_mod_cast hn
  have hh := (tendsto_rpow_neg_atTop (show 0<1/(2*((N/2:ℕ):ℝ)) by positivity)).eventually_lt_const hρ
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hh.and (eventually_ge_atTop (2:ℝ)))
  refine ⟨max M 2,le_max_right _ _,η,hη,?_⟩
  intro R hR o ho
  have hh' := hM R ((le_max_left _ _).trans hR)
  exact h R hh'.2 hh'.1.le o ho

/-- The full clipped critical obstruction to a sequence obeying the Maxwell
factor and the paper's characteristic invariance and translation tests.
The actual scaled undamped orbits, not a lower-bound surrogate, define all
displacements in the no-escape conclusion. -/
theorem no_critical_hamiltonian_escape
    {W B : Type*} [MeasurableSpace W] [MeasurableSpace B]
    (N : ℕ) (hN : 0<N) (hn : 0<N/2) (k : ℝ) (hk : 1<k)
    (μ : ℕ→Measure W) [∀ j, IsProbabilityMeasure (μ j)]
    (ν : ℕ→Measure (W×B)) [∀ j, IsProbabilityMeasure (ν j)]
    (MB : Measure B) [IsProbabilityMeasure MB]
    (readout : Bool→B→ℝ) (hread : ∀ b, Measurable (readout b))
    (T : ℝ≥0) (hgauss : ∀ b u, (∫ z, phase u (readout b z) ∂MB) =
      (Real.exp (-(T:ℝ)*u^2/2):ℂ)) (R : W→ℝ) (hR : Measurable R) (hR1 : ∀ w,1≤R w)
    (o : ∀ w, ScaledOrbit N k (critEps N (R w)))
    (hin : ∀ w, scaledInitialEnergy k (critEps N (R w)) ((o w).x 0) ((o w).y 0)=1-(R w)⁻¹)
    (hD : ∀ b, Measurable (fun p : ℝ×W => bathVelocity (R p.2) (o p.2).y b p.1))
    (V : Bool→ℝ→ℕ→W×B→ℝ)
    (hTV : ∀ (f : ℕ→W×B→ℂ), (∀ j, Measurable (f j)) → (∀ j z, ‖f j z‖≤1) →
      Tendsto (fun j => (∫ z, f j z ∂ν j) -
        ∫ z, f j z ∂(μ j).prod MB) atTop (𝓝 0))
    (hinv : ∀ b t, t∈Icc (0:ℝ) 1 → ∀ u : ℝ,
      Tendsto (fun j => ∫ z, phase u (V b t j z) ∂ν j)
        atTop (𝓝 ((Real.exp (-(T:ℝ)*u^2/2):ℂ))))
    (hshift : ∀ b t, t∈Icc (0:ℝ) 1 → ∀ u : ℝ, Tendsto (fun j =>
      (∫ z, phase u (V b t j z) ∂ν j) -
        ∫ z, phase u (readout b z.2+bathVelocity (R z.1) (o z.1).y b t) ∂ν j) atTop (𝓝 0)) :
    ¬ (∀ M : ℝ, Tendsto (fun j => (μ j).real {w | M≤R w}) atTop (𝓝 1)) := by
  intro escape
  let U : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
  letI : IsProbabilityMeasure U := ⟨by simp [U,Real.volume_Icc]⟩
  let D (b : Bool) (t : ℝ) (w : W) := bathVelocity (R w) (o w).y b t
  let cap (b : Bool) (t : ℝ) (w : W) := min 1 ((D b t w)^2)
  have hcap (b) (t) (w) : 0≤cap b t w ∧ cap b t w≤1 :=
    ⟨le_min zero_le_one (sq_nonneg _),min_le_left _ _⟩
  have hmD (b) (t) : Measurable (D b t) := (hD b).comp (measurable_const.prodMk measurable_id)
  have hmcap (b) : Measurable (Function.uncurry (cap b)) := by
    change Measurable (fun p : ℝ×W => min 1 ((D b p.1 p.2)^2))
    exact measurable_const.min ((hD b).pow_const 2)
  have hpt (b) (t) (ht:t∈Icc (0:ℝ) 1) :
      Tendsto (fun j => ∫ w, cap b t w ∂μ j) atTop (𝓝 0) := by
    exact maxwell_product_cancel μ ν MB (readout b) (hread b) T (hgauss b) (V b t)
      (fun _ => D b t) hTV
      (fun _ => hmD b t) (hinv b t ht) (hshift b t ht)
  have hs (b) : Tendsto (fun j => ∫ t, ∫ w, cap b t w ∂μ j ∂U) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (μ:=U) (F:=fun j t => ∫ w, cap b t w ∂μ j) (f:=fun _ => (0:ℝ)) (fun _ => 1)
      (fun j => (hmcap b).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      (integrable_const _) (fun j => ae_of_all _ (fun t => by
        simpa using norm_integral_le_of_norm_le_const (μ:=μ j) (ae_of_all _ (fun w => by
          rw [Real.norm_eq_abs,abs_of_nonneg (hcap b t w).1]; exact (hcap b t w).2))))
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ (hpt b)))
    simpa using h
  have hswap (b) (j) : ∫ (t:ℝ), ∫ (w:W), cap b t w ∂μ j ∂U =
      ∫ (w:W), ∫ (t:ℝ), cap b t w ∂U ∂μ j := by
    apply integral_integral_swap
    refine Integrable.of_bound (hmcap b).aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    change ‖cap b p.1 p.2‖≤1
    rw [Real.norm_eq_abs,abs_of_nonneg (hcap b p.1 p.2).1]
    exact (hcap b p.1 p.2).2
  have he (b) : Tendsto (fun j => ∫ (w:W), ∫ t, cap b t w ∂U ∂μ j) atTop (𝓝 0) := by
    simp_rw [←hswap b]
    exact hs b
  obtain ⟨M,hM,η,hη,hlow⟩ := eventually_critical_clipped hN hn k hk
  let Good := {w | M≤R w}
  have hmG : MeasurableSet Good := measurableSet_le measurable_const hR
  have hb (j) : η*(μ j).real Good ≤
      (∫ (w:W), ∫ t, cap false t w ∂U ∂μ j) +
      (∫ (w:W), ∫ t, cap true t w ∂U ∂μ j) := by
    have hbs (b) : Integrable (fun w => ∫ t, cap b t w ∂U) (μ j) := by
      apply Integrable.of_bound ((hmcap b).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) 1
      apply ae_of_all
      intro w
      simpa using norm_integral_le_of_norm_le_const (μ:=U) (ae_of_all _ (fun t => by
          rw [Real.norm_eq_abs,abs_of_nonneg (hcap b t w).1]; exact (hcap b t w).2))
    rw [← integral_add (hbs false) (hbs true),mul_comm]
    have hI : ∫ _w in Good, η ∂μ j = (μ j).real Good * η := by
      rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    rw [← hI,← integral_indicator hmG]
    apply integral_mono ((integrable_const _).indicator hmG) ((hbs false).add (hbs true))
    intro w
    change Good.indicator (fun _=>η) w ≤ (∫ t, cap false t w ∂U)+(∫ t, cap true t w ∂U)
    by_cases hw : w∈Good
    · rw [indicator_of_mem hw]
      have h0 : 0≤R w := (by norm_num : (0:ℝ)≤1).trans (hR1 w)
      have hint (b) : Integrable (fun t => cap b t w) U := by
        refine Integrable.of_bound (((hmcap b).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
          1 (ae_of_all _ (fun t => by
            rw [Real.norm_eq_abs,abs_of_nonneg (hcap b t w).1]
            exact (hcap b t w).2))
      have hh : η≤clippedWindow (R w) (o w).y := hlow (R w) hw (o w) (hin w)
      apply hh.trans
      unfold clippedWindow U
      rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
        ← integral_add (hint false) (hint true)]
      exact integral_mono_of_nonneg (ae_of_all _ (fun _ =>
        le_min zero_le_one (by unfold bathSquare; positivity))) ((hint false).add (hint true))
        (ae_of_all _ (fun t => by
          change min 1 (bathSquare (R w) ((o w).y t)) ≤ cap false t w+cap true t w
          rw [bathSquare_actual h0]
          exact clip_add_le (sq_nonneg _) (sq_nonneg _)))
    · rw [indicator_of_notMem hw]
      exact add_nonneg (integral_nonneg (fun t => (hcap false t w).1))
        (integral_nonneg (fun t => (hcap true t w).1))
  have hl := (escape M).const_mul η
  have hr := (he false).add (he true)
  simp only [mul_one,add_zero] at hl hr
  exact (not_le.mpr hη) (le_of_tendsto_of_tendsto' hl hr hb)

end HairerCritical
