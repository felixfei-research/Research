import FA1FEntropyObservable
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

lemma actual_markov_add {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f g : FrontContinuumObs) :
    actualFrontOperator hq hQ ht (f+g)=actualFrontOperator hq hQ ht f+actualFrontOperator hq hQ ht g := by
  apply tendsto_nhds_unique (actualFrontOperator_tendsto hq hQ ht (f+g))
  simpa only [map_add] using
    (actualFrontOperator_tendsto hq hQ ht f).add (actualFrontOperator_tendsto hq hQ ht g)

lemma actual_markov_smul {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (c : ℝ) (f : FrontContinuumObs) :
    actualFrontOperator hq hQ ht (c • f)=c • actualFrontOperator hq hQ ht f := by
  apply tendsto_nhds_unique (actualFrontOperator_tendsto hq hQ ht (c • f))
  simpa only [map_smul] using (actualFrontOperator_tendsto hq hQ ht f).const_smul c

lemma actual_markov_neg {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) :
    actualFrontOperator hq hQ ht (-f)= -actualFrontOperator hq hQ ht f := by
  have E (g : FrontContinuumObs) : (-1:ℝ) • g = -g := by
    ext x
    change (-1:ℝ)*g x = -g x
    ring
  simpa only [E] using actual_markov_smul hq hQ ht (-1) f

lemma actual_markov_sub {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f g : FrontContinuumObs) :
    actualFrontOperator hq hQ ht (f-g)=actualFrontOperator hq hQ ht f-actualFrontOperator hq hQ ht g := by
  simp only [sub_eq_add_neg,actual_markov_add,actual_markov_neg]

lemma actual_markov_positive {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) (hf : ∀ x,0≤f x) (x : State) :
    0≤actualFrontOperator hq hQ ht f x := by
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((BoundedContinuousFunction.continuous_eval_const (x:=x)).continuousAt.tendsto.comp
      (actualFrontOperator_tendsto hq hQ ht f))
  intro N
  exact finiteFrontSemigroup_positive N hq hQ ht _ (fun u=>hf (extendState N u)) _

lemma actual_markov_one {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) :
    actualFrontOperator hq hQ ht (1:FrontContinuumObs)=1 := by
  apply tendsto_nhds_unique (actualFrontOperator_tendsto hq hQ ht (1:FrontContinuumObs))
  convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:FrontContinuumObs)) atTop (𝓝 1)) using 1
  funext N
  ext x
  exact finiteFrontSemigroup_one N q t (restrictState N x)

def obsAbs (f : FrontContinuumObs) : FrontContinuumObs :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x=>|f x|,f.continuous.abs⟩

lemma obsAbs_eval (f : FrontContinuumObs) (x : State) : obsAbs f x=|f x| := rfl

lemma actual_markov_abs_le {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) (x : State) :
    |actualFrontOperator hq hQ ht f x| ≤ actualFrontOperator hq hQ ht (obsAbs f) x := by
  have hminus := actual_markov_positive hq hQ ht (obsAbs f-f)
    (fun y => sub_nonneg.mpr (le_abs_self (f y))) x
  have hplus := actual_markov_positive hq hQ ht (obsAbs f+f)
    (fun y => by change 0≤|f y|+f y; linarith [neg_abs_le (f y)]) x
  rw [actual_markov_sub] at hminus
  rw [actual_markov_add] at hplus
  change 0≤actualFrontOperator hq hQ ht (obsAbs f) x-actualFrontOperator hq hQ ht f x at hminus
  change 0≤actualFrontOperator hq hQ ht (obsAbs f) x+actualFrontOperator hq hQ ht f x at hplus
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- L¹ contraction is for the actual limiting Markov operator, in any
stationary probability law for it, not a supplied operator norm premise. -/
theorem actual_front_L1_contraction {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    (f : FrontContinuumObs) :
    (∫ x,|actualFrontOperator hq hQ ht f x| ∂ρ) ≤ ∫ x,|f x| ∂ρ := by
  have H := integral_mono ((obsAbs (actualFrontOperator hq hQ ht f)).integrable ρ)
    ((actualFrontOperator hq hQ ht (obsAbs f)).integrable ρ) (actual_markov_abs_le hq hQ ht f)
  rw [hρ hq hQ t ht (obsAbs f)] at H
  exact H

#print axioms actual_front_L1_contraction

lemma actual_markov_zero_time {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (f : FrontContinuumObs) : actualFrontOperator hq hQ (le_refl (0:ℝ)) f=f := by
  apply tendsto_nhds_unique (actualFrontOperator_tendsto hq hQ le_rfl f)
  convert truncateObservable_norm_limit f using 1
  funext N
  ext x
  change finiteFrontSemigroup N q 0 (f ∘ extendState N) (restrictState N x) =
    f (extendState N (restrictState N x))
  unfold finiteFrontSemigroup
  simp

#print axioms actual_markov_zero_time
end FA1FFront
