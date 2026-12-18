import FA1FMarkedSemigroup
open Filter MeasureTheory
open scoped Interval Topology BigOperators
noncomputable section
namespace FA1FFront

lemma boundaryObs_mono {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    {F G : MarkedFamily} (h : ∀ z x, F z x≤G z x) (z : ℤ) (x : State) :
    boundaryObs q F z x≤boundaryObs q G z x := by
  rw [boundaryObs_exact,boundaryObs_exact]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ _) hq)
    (mul_le_mul_of_nonneg_left (h _ _) (sub_nonneg.mpr hQ))

lemma boundaryObs_add (q : ℝ) (F G : MarkedFamily) (z : ℤ) :
    boundaryObs q (fun j=>F j+G j) z = boundaryObs q F z+boundaryObs q G z := by
  ext x
  simp only [boundaryObs_exact,BoundedContinuousFunction.add_apply]
  ring

lemma attemptCoefficient_integrand_continuous (P : InteriorFlow) (hP : Continuous (Function.uncurry P))
    (q : ℝ) (f : MarkedFamily) (k : ℕ) (t : ℝ) (z : ℤ) :
    Continuous (fun s : ℝ=>P s (boundaryObs q (attemptCoefficient P q f k (t-s)) z)) :=
  hP.comp ((continuous_id : Continuous (fun s : ℝ=>s)).prodMk
    (boundaryObs_continuous_family q _ (fun j=>(attemptCoefficient_continuous P hP q f k j).comp
      ((continuous_const : Continuous (fun _ : ℝ=>t)).sub continuous_id)) z))

lemma attemptCoefficient_mono {P : InteriorFlow} (hP : Continuous (Function.uncurry P))
    (hM : ∀ s≥0, ∀ f g : FrontObs, (∀ x,f x≤g x) → ∀ x, P s f x≤P s g x)
    {q : ℝ} (hq : 0≤q) (hQ : q≤1) {F G : MarkedFamily}
    (H : ∀ z x,F z x≤G z x) (k : ℕ) (t : ℝ) (ht : 0≤t) (z : ℤ) (x : State) :
    attemptCoefficient P q F k t z x ≤ attemptCoefficient P q G k t z x := by
  induction k generalizing t z x with
  | zero => exact hM t ht _ _ (H z) x
  | succ k ih =>
    let F' := fun s : ℝ=>P s (boundaryObs q (attemptCoefficient P q F k (t-s)) z)
    let G' := fun s : ℝ=>P s (boundaryObs q (attemptCoefficient P q G k (t-s)) z)
    let ev : FrontObs →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    have CF : Continuous F' := attemptCoefficient_integrand_continuous P hP q F k t z
    have CG : Continuous G' := attemptCoefficient_integrand_continuous P hP q G k t z
    change ev (∫ s in 0..t,F' s) ≤ ev (∫ s in 0..t,G' s)
    rw [←ev.intervalIntegral_comp_comm (CF.intervalIntegrable (μ:=volume) 0 t),
      ←ev.intervalIntegral_comp_comm (CG.intervalIntegrable (μ:=volume) 0 t)]
    apply intervalIntegral.integral_mono_on ht
      ((ev.continuous.comp CF).intervalIntegrable 0 t) ((ev.continuous.comp CG).intervalIntegrable 0 t)
    intro s hs
    exact hM s hs.1 _ _ (fun u=>boundaryObs_mono hq hQ
      (fun j x=>ih (t-s) (sub_nonneg.mpr hs.2) j x) z u) x

lemma attemptCoefficient_add {P : InteriorFlow} (hP : Continuous (Function.uncurry P))
    (hA : ∀ s, ∀ f g : FrontObs, P s (f+g)=P s f+P s g)
    (q : ℝ) (F G : MarkedFamily) (k : ℕ) (t : ℝ) (z : ℤ) :
    attemptCoefficient P q (fun j=>F j+G j) k t z =
      attemptCoefficient P q F k t z + attemptCoefficient P q G k t z := by
  induction k generalizing t z with
  | zero => exact hA t _ _
  | succ k ih =>
    have E (s : ℝ) : attemptCoefficient P q (fun j=>F j+G j) k (t-s) =
        (fun j=>attemptCoefficient P q F k (t-s) j+attemptCoefficient P q G k (t-s) j) :=
      funext fun j=>ih (t-s) j
    simp only [attemptCoefficient,E,boundaryObs_add,hA]
    exact intervalIntegral.integral_add
      ((attemptCoefficient_integrand_continuous P hP q F k t z).intervalIntegrable (μ:=volume) 0 t)
      ((attemptCoefficient_integrand_continuous P hP q G k t z).intervalIntegrable (μ:=volume) 0 t)

lemma actualInteriorTime_mono {q : ℝ} (hq : 0≤q) (hQ : q≤1) (s : ℝ) (hs : 0≤s)
    (f g : FrontObs) (H : ∀ x,f x≤g x) (x : State) :
    actualInteriorTime hq hQ s f x≤actualInteriorTime hq hQ s g x := by
  have E := actual_interior_markov_positive hq hQ (le_max_left 0 s) (g-f)
    (fun y=>sub_nonneg.mpr (H y)) x
  rw [actual_interior_markov_sub] at E
  exact sub_nonneg.mp E

lemma actual_attemptCoeff_summable {q C : ℝ} (hq : 0≤q) (hQ : q≤1) (hC : 0≤C)
    (F : MarkedFamily) (hF : ∀ z,‖F z‖≤C) (t : ℝ) (ht : 0≤t) (z : ℤ) :
    Summable (fun k=>attemptCoefficient (actualInteriorTime hq hQ) q F k t z) :=
  (attempt_count_weights_summable t C).of_norm_bounded (fun k=>
    attemptCoefficient_bound (actualInteriorTime_joint_continuous hq hQ)
      (fun s _ g=>actual_interior_markov_norm_le hq hQ (le_max_left 0 s) g) hq hQ hC F hF k t ht z)

theorem actual_attemptLaw_mono {q C D : ℝ} (hq : 0≤q) (hQ : q≤1)
    (hC : 0≤C) (hD : 0≤D) {F G : MarkedFamily}
    (hF : ∀ z, ‖F z‖≤C) (hG : ∀ z, ‖G z‖≤D) (t : ℝ) (ht : 0≤t) (z : ℤ) (x : State)
    (H : ∀ z x,F z x≤G z x) :
    applyAttemptLaw (actualInteriorTime hq hQ) q F t z x≤
    applyAttemptLaw (actualInteriorTime hq hQ) q G t z x := by
  let ev : FrontObs →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
  change Real.exp (-t)*ev (∑' k,attemptCoefficient (actualInteriorTime hq hQ) q F k t z)≤
    Real.exp (-t)*ev (∑' k,attemptCoefficient (actualInteriorTime hq hQ) q G k t z)
  have SF := actual_attemptCoeff_summable hq hQ hC F hF t ht z
  have SG := actual_attemptCoeff_summable hq hQ hD G hG t ht z
  rw [ev.map_tsum SF,ev.map_tsum SG]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact Summable.tsum_le_tsum
    (fun k=>attemptCoefficient_mono (actualInteriorTime_joint_continuous hq hQ)
      (actualInteriorTime_mono hq hQ) hq hQ H k t ht z x) (ev.summable SF) (ev.summable SG)

theorem actual_attemptLaw_add {q C D : ℝ} (hq : 0≤q) (hQ : q≤1)
    (hC : 0≤C) (hD : 0≤D) (F G : MarkedFamily)
    (hF : ∀ z, ‖F z‖≤C) (hG : ∀ z, ‖G z‖≤D) (t : ℝ) (ht : 0≤t) (z : ℤ) :
    applyAttemptLaw (actualInteriorTime hq hQ) q (fun j=>F j+G j) t z =
      applyAttemptLaw (actualInteriorTime hq hQ) q F t z+
      applyAttemptLaw (actualInteriorTime hq hQ) q G t z := by
  unfold applyAttemptLaw
  simp_rw [attemptCoefficient_add (actualInteriorTime_joint_continuous hq hQ)
    (show ∀ s f g, actualInteriorTime hq hQ s (f+g)=_ from
      fun s f g=>actual_interior_markov_add hq hQ (le_max_left 0 s) f g)]
  rw [Summable.tsum_add (actual_attemptCoeff_summable hq hQ hC F hF t ht z)
    (actual_attemptCoeff_summable hq hQ hD G hG t ht z),smul_add]

#print axioms actual_attemptLaw_mono
#print axioms actual_attemptLaw_add
end FA1FFront
