import AABPoissonOrderedSimplex
open MeasureTheory ProbabilityTheory Set Matrix Finset
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

theorem finite_product_volume_integral (k : ℕ) (f : Fin k → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin k → ℝ, ∏ i, f i (x i) ∂volume) =
      ∏ i, ∫⁻ y, f i y ∂volume := by
  induction k with
  | zero =>
    rw [Measure.volume_pi_eq_dirac (fun _ : Fin 0 => (0 : ℝ))]
    simp
  | succ k ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
    let F (p : ℝ × (Fin k → ℝ)) := f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)
    have hF : Measurable F := (hf 0).comp measurable_fst |>.mul
      (Finset.measurable_prod _ fun i _ => (hf i.succ).comp ((measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd : ℝ × (Fin k → ℝ) → (Fin k → ℝ)))))
    have H (x : Fin (k+1) → ℝ) : F (E x) = ∏ i, f i (x i) := by
      rw [Fin.prod_univ_succ]
      rfl
    change MeasurePreserving E (volume : Measure (Fin (k+1)→ℝ))
      (volume : Measure (ℝ × (Fin k→ℝ))) at he
    simp_rw [← H]
    rw [← lintegral_map hF he.measurable, he.map_eq]
    change (∫⁻ p, F p ∂(volume : Measure ℝ).prod volume) = _
    unfold F
    let g (x : Fin k → ℝ) := ∏ i : Fin k, f i.succ (x i)
    have hg : Measurable g := Finset.measurable_prod _ (fun i _ =>
      (hf i.succ).comp (measurable_pi_apply i))
    change (∫⁻ p : ℝ × (Fin k→ℝ), f 0 p.1 * g p.2 ∂(volume : Measure ℝ).prod volume) = _
    rw [lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable]
    unfold g
    rw [ih (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

theorem finite_product_exponential_density (k : ℕ) {r : ℝ} (hr : 0<r) :
    Measure.pi (fun _ : Fin k => expMeasure r) =
      (volume : Measure (Fin k→ℝ)).withDensity (fun x => ∏ i, exponentialPDF r (x i)) := by
  haveI := isProbabilityMeasure_expMeasure hr
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (.univ_pi hS), ← lintegral_indicator (.univ_pi hS)]
  have H (x : Fin k→ℝ) :
      (Set.univ.pi S).indicator (fun x => ∏ i, exponentialPDF r (x i)) x =
        ∏ i, (S i).indicator (exponentialPDF r) (x i) := by
    by_cases hx : x ∈ Set.univ.pi S
    · simp only [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl (fun i _ => (Set.indicator_of_mem
        (Set.mem_univ_pi.mp hx i) _).symm)
    · simp only [Set.indicator_of_notMem hx]
      obtain ⟨i,hi⟩ : ∃ i, x i ∉ S i := by simpa [Set.mem_univ_pi] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [H]
  rw [finite_product_volume_integral _ _ (fun i => (exponentialPDF_meas r).indicator (hS i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [lintegral_indicator (hS i),expMeasure_eq_weighted_volume,withDensity_apply _ (hS i)]

/-- On the exact iid exponential gap law for the first k+1 events, censoring
by the next independent gap at T yields the ordered-time Janossy measure. -/
theorem iid_arrival_times_janossy (k : ℕ) {r T : ℝ} (hr : 0<r) :
    (((Measure.pi fun _ : Fin (k+1) => expMeasure r).restrict (arrivalGapHorizon k T)).withDensity
      (fun x => expMeasure r (Ioi (T-arrivalCumulative x (Fin.last k))))).map arrivalCumulative =
      ENNReal.ofReal (r^(k+1)*Real.exp (-(r*T))) • volume.restrict (arrivalTimeSimplex k T) := by
  have hf : Measurable (fun x : Fin (k+1)→ℝ => ∏ i, exponentialPDF r (x i)) :=
    Finset.measurable_prod _ fun _ _ => (exponentialPDF_meas r).comp (measurable_pi_apply _)
  have hg : Measurable (fun x : Fin (k+1)→ℝ => expMeasure r (Ioi (T-arrivalCumulative x (Fin.last k)))) := by
    simp_rw [expMeasure_survival hr]
    have H : Measurable (fun x : Fin (k+1)→ℝ => T-arrivalCumulative x (Fin.last k)) :=
      measurable_const.sub ((measurable_pi_apply _).comp (arrivalCumulative_lebesgue_preserving _).measurable)
    exact ENNReal.measurable_ofReal.comp
      (((measurable_const.mul H).neg.exp).piecewise (measurableSet_le measurable_const H) measurable_const)
  rw [finite_product_exponential_density _ hr,restrict_withDensity (arrivalGapHorizon_measurable _ _),
    ← withDensity_mul _ hf hg]
  exact arrival_ordered_simplex_exact_density k hr

#print axioms iid_arrival_times_janossy
end AABFluid
