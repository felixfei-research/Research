import HairerCriticalPhysical
import HairerCriticalNonescape
import HairerPhaseStable

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
namespace HairerCritical
open HairerObserve

noncomputable def maxwellBath (T : ℝ≥0) : Measure (ℝ×ℝ) :=
  (gaussianReal 0 T).prod (gaussianReal 0 T)

instance (T : ℝ≥0) : IsProbabilityMeasure (maxwellBath T) := by
  unfold maxwellBath
  infer_instance

def readBath (b : Bool) (z : ℝ×ℝ) : ℝ := if b then z.2 else z.1

theorem readBath_measurable (b : Bool) : Measurable (readBath b) := by
  cases b
  · exact measurable_fst
  · exact measurable_snd

theorem maxwellBath_char (T : ℝ≥0) (b : Bool) (u : ℝ) :
    (∫ z, phase u (readBath b z) ∂maxwellBath T) = (Real.exp (-(T:ℝ)*u^2/2):ℂ) := by
  cases b
  · have h := integral_prod_mul (μ:=gaussianReal 0 T) (ν:=gaussianReal 0 T)
      (phase u) (fun _ : ℝ => (1:ℂ))
    simp only [mul_one,integral_const,measureReal_univ_eq_one,one_smul] at h
    exact h.trans (char_real_exp u)
  · have h := integral_prod_mul (μ:=gaussianReal 0 T) (ν:=gaussianReal 0 T)
      (fun _ : ℝ => (1:ℂ)) (phase u)
    simp only [one_mul,integral_const,measureReal_univ_eq_one,one_smul] at h
    exact h.trans (char_real_exp u)

noncomputable def observePhysical {N : ℕ} {k : ℝ} (o : PhysicalOrbit N k)
    (b : Bool) (t : ℝ) : ℝ := o.p (o.radius^(-alpha k)*t) (endpoint b)

theorem critical_physical_bath_nonescape
    {W : Type*} [MeasurableSpace W]
    (N : ℕ) (hN : 0<N) (hn : 0<N/2) (k : ℝ) (hk : 1<k) (hcrit : criticalPinning N k)
    (μ : ℕ→Measure W) [∀ j, IsProbabilityMeasure (μ j)]
    (ν : ℕ→Measure (W×(ℝ×ℝ))) [∀ j, IsProbabilityMeasure (ν j)]
    (T : ℝ≥0)
    (rest : W→PhysicalOrbit N k) (full : W×(ℝ×ℝ)→PhysicalOrbit N k)
    (hR : Measurable (fun w => (rest w).radius))
    (hD : ∀ b, Measurable (fun z : ℝ×W => observePhysical (rest z.2) b z.1))
    (hV : ∀ b t, Measurable (fun z => observePhysical (full z) b t))
    (hTV : ∀ (f : ℕ→W×(ℝ×ℝ)→ℂ), (∀ j, Measurable (f j)) → (∀ j z, ‖f j z‖≤1) →
      Tendsto (fun j => (∫ z, f j z ∂ν j) -
        ∫ z, f j z ∂(μ j).prod (maxwellBath T)) atTop (𝓝 0))
    (hinv : ∀ b t, t∈Icc (0:ℝ) 1 → ∀ u : ℝ,
      Tendsto (fun j => (∫ z, phase u (observePhysical (full z) b t) ∂ν j) -
        ∫ z, phase u (readBath b z.2) ∂ν j) atTop (𝓝 0))
    (hshift : ∀ b t, t∈Icc (0:ℝ) 1 → ∀ δ > 0,
      Tendsto (fun j => (ν j).real {z | δ < |observePhysical (full z) b t-
        (readBath b z.2+observePhysical (rest z.1) b t)|}) atTop (𝓝 0)) :
    ¬ (∀ M : ℝ, Tendsto (fun j => (μ j).real {w | M≤(rest w).radius}) atTop (𝓝 1)) := by
  have hf (w : W) (b : Bool) (t : ℝ) :
    bathVelocity (rest w).radius ((rest w).scale hk hcrit).y b t =
      observePhysical (rest w) b t := (rest w).physical_bath_velocity hk hcrit t (endpoint b)
  refine no_critical_hamiltonian_escape N hN hn k hk μ ν (maxwellBath T)
    readBath readBath_measurable T (maxwellBath_char T) (fun w => (rest w).radius)
    hR (fun w => (rest w).radius_ge_one hk) (fun w => (rest w).scale hk hcrit)
    (fun w => (rest w).scale_energy hk hcrit) ?_ (fun b t _ z => observePhysical (full z) b t) hTV ?_ ?_
  · intro b
    simpa only [hf] using hD b
  · intro b t ht u
    let f (j : ℕ) (z : W×(ℝ×ℝ)) := phase u (readBath b z.2)
    have hm (j) : Measurable (f j) :=
      (by unfold f phase; have h := readBath_measurable b; fun_prop)
    have h := hTV f hm (fun _ _ => (norm_phase _ _).le)
    have he j : (∫ z, f j z ∂(μ j).prod (maxwellBath T)) =
        (Real.exp (-(T:ℝ)*u^2/2):ℂ) := by
      have hi := integral_prod_mul (μ:=μ j) (ν:=maxwellBath T)
        (fun _ : W => (1:ℂ)) (fun p => phase u (readBath b p))
      simp only [one_mul,integral_const,measureReal_univ_eq_one,one_smul] at hi
      exact hi.trans (maxwellBath_char T b u)
    have h' := (hinv b t ht u).add h
    have heq (j) :
      (( (∫ z, phase u (observePhysical (full z) b t) ∂ν j) -
          ∫ z, phase u (readBath b z.2) ∂ν j) +
        ((∫ z, f j z ∂ν j) - ∫ z, f j z ∂(μ j).prod (maxwellBath T))) +
            (Real.exp (-(T:ℝ)*u^2/2):ℂ) =
          ∫ z, phase u (observePhysical (full z) b t) ∂ν j := by
      rw [he]
      dsimp [f]
      ring
    have H := h'.add_const (Real.exp (-(T:ℝ)*u^2/2):ℂ)
    simp only [zero_add] at H
    exact H.congr' (Eventually.of_forall heq)
  · intro b t ht u
    simp only [hf]
    exact phase_test_transfer ν (fun _ z => observePhysical (full z) b t)
      (fun _ z => readBath b z.2+observePhysical (rest z.1) b t)
      (fun _ => hV b t)
      (fun _ => ((readBath_measurable b).comp measurable_snd).add
        ((hD b).comp ((measurable_const).prodMk measurable_fst)))
      (hshift b t ht) u

#print axioms critical_physical_bath_nonescape
end HairerCritical
