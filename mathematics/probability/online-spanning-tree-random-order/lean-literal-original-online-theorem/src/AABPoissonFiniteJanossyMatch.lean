import AABPoissonClockNormalization
open MeasureTheory ProbabilityTheory Set Function Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

def janossyIndependentMarks {Y : Type} [MeasurableSpace Y] (marks : Measure Y)
    (k : ℕ) (r T : ℝ) : Measure ((Fin (k+1)→ℝ) × (Fin (k+1)→Y)) :=
  ((((Measure.pi fun _ : Fin (k+1) => expMeasure r).restrict (arrivalGapHorizon k T)).withDensity
      (fun x => expMeasure r (Ioi (T-arrivalCumulative x (Fin.last k))))).map
      arrivalCumulative).prod (Measure.pi fun _ : Fin (k+1) => marks)

theorem janossy_uniform_no_atoms (T : ℝ) : NoAtoms (janossyTimeUniform T) := by
  constructor
  intro x
  have h : (volume : Measure ℝ) ({x} ∩ Ioc 0 T) = 0 :=
    measure_mono_null Set.inter_subset_left (measure_singleton x)
  simp [janossyTimeUniform,Measure.smul_apply,Measure.restrict_apply (measurableSet_singleton x),h]

theorem janossy_clock_mark_marginal {Y : Type} [MeasurableSpace Y]
    (marks : Measure Y) [IsProbabilityMeasure marks] (T : ℝ) :
    ((janossyTimeUniform T).prod marks).map Prod.fst = janossyTimeUniform T := by
  rw [Measure.map_fst_prod,measure_univ,one_smul]

theorem poisson_vs_iid_gap_marked_count_fiber {Y : Type} [MeasurableSpace Y]
    (marks : Measure Y) [IsProbabilityMeasure marks] (k : ℕ) {r T : ℝ}
    (hr : 0<r) (hT : 0<T) (F : (Fin (k+1)→ℝ×Y) → ℝ≥0∞) (hf : Measurable F)
    (hs : ∀ (σ : Equiv.Perm (Fin (k+1))) z, F (z ∘ σ) = F z) :
    poissonPMF ((r*T).toNNReal) (k+1) *
        (∫⁻ z,F z ∂Measure.pi fun _ : Fin (k+1) => (janossyTimeUniform T).prod marks) =
      ∫⁻ p, F (fun i => (p.1 i,p.2 i)) ∂janossyIndependentMarks marks k r T := by
  let m := k+1
  let μ := (janossyTimeUniform T).prod marks
  let G : ((Fin m→ℝ) × (Fin m→Y)) → ℝ≥0∞ := fun p => F (fun i => (p.1 i,p.2 i))
  let R : (Fin m→ℝ×Y) → (Fin m→ℝ) × (Fin m→Y) :=
    fun p => ((fun i => (p i).1),(fun i => (p i).2))
  let S : Set (Fin m→ℝ) := {z | StrictMono z}
  have hS : MeasurableSet S := by
    have E : S = ⋂ i : Fin m, ⋂ j : Fin m, if i<j then {z | z i < z j} else Set.univ := by
      ext x; simp only [S,Set.mem_setOf_eq,Set.mem_iInter]
      constructor
      · intro h i j; split
        · exact h ‹_›
        · exact Set.mem_univ _
      · intro h i j hij
        simpa [hij] using h i j
    rw [E]; apply MeasurableSet.iInter; intro i; apply MeasurableSet.iInter; intro j
    split
    · exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    · exact MeasurableSet.univ
  have hR : Measurable R := (measurable_pi_lambda _ fun i =>
    measurable_fst.comp (measurable_pi_apply i)).prodMk (measurable_pi_lambda _ fun i =>
    measurable_snd.comp (measurable_pi_apply i))
  have hG : Measurable G := hf.comp (measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  haveI := janossyTimeUniform_probability hT
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  haveI : NoAtoms (μ.map Prod.fst) := by
    unfold μ
    rw [janossy_clock_mark_marginal]
    exact janossy_uniform_no_atoms T
  have H := iid_marked_order_factorial μ measurable_fst m F hf hs
  change poissonPMF ((r*T).toNNReal) m * (∫⁻ z,F z ∂Measure.pi fun _ : Fin m => μ) =
    ∫⁻ p,G p ∂janossyIndependentMarks marks k r T
  rw [H, ← mul_assoc,poissonPMF_factorial_cancel, janossyIndependentMarks,
    iid_arrival_times_janossy k hr]
  have EL :
      (∫⁻ z in {z : Fin m→ℝ×Y | StrictMono (Prod.fst ∘ z)}, F z ∂Measure.pi (fun _ => μ)) =
      ∫⁻ p, G p ∂(((Measure.pi fun _ : Fin m => janossyTimeUniform T).restrict S).prod
        (Measure.pi fun _ : Fin m => marks)) := by
    have hsU : MeasurableSet (S ×ˢ (Set.univ : Set (Fin m→Y))) := hS.prod MeasurableSet.univ
    have he : {z : Fin m→ℝ×Y | StrictMono (Prod.fst ∘ z)} =
        R ⁻¹' (S ×ˢ (Set.univ : Set (Fin m→Y))) := by ext z; simp [R,S,Function.comp_def]
    have HP := janossy_clock_and_mark_array marks m hT
    change (Measure.pi (fun _ : Fin m => μ)).map R = _ at HP
    rw [he]
    calc
      _ = ∫⁻ p, G p ∂((Measure.pi fun _ : Fin m => μ).restrict (R ⁻¹' (S ×ˢ Set.univ))).map R := by
        rw [lintegral_map hG hR]
      _ = _ := by
        rw [← Measure.restrict_map hR hsU,HP]
        have hh := Measure.prod_restrict (μ:=Measure.pi (fun _ : Fin m => janossyTimeUniform T))
          (ν:=Measure.pi (fun _ : Fin m => marks)) S Set.univ
        simpa only [Measure.restrict_univ] using congrArg (fun μ => ∫⁻ p,G p ∂μ) hh.symm
  rw [EL,janossy_uniform_ordered_clock_measure k hT,Measure.prod_smul_left,
    Measure.prod_smul_left,lintegral_smul_measure,lintegral_smul_measure]
  simp only [smul_eq_mul,← mul_assoc]
  congr 1
  have hrt : 0≤r*T := mul_nonneg hr.le hT.le
  rw [Real.coe_toNNReal _ hrt, ← ENNReal.ofReal_inv_of_pos hT,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr hT.le),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [m]
  rw [mul_assoc, ← mul_pow, mul_assoc r T T⁻¹,mul_inv_cancel₀ hT.ne',mul_one,mul_comm]

#print axioms poisson_vs_iid_gap_marked_count_fiber
end AABFluid
