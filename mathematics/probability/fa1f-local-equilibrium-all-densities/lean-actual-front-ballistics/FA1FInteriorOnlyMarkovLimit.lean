import FA1FInteriorOnlyAllTimes
import FA1FFrontMarkovLimit
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

lemma actual_interior_markov_add {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f g : FrontContinuumObs) :
    actualInteriorOperator hq hQ ht (f+g)=actualInteriorOperator hq hQ ht f+actualInteriorOperator hq hQ ht g := by
  apply tendsto_nhds_unique (actualInteriorOperator_tendsto hq hQ ht (f+g))
  simpa only [map_add] using
    (actualInteriorOperator_tendsto hq hQ ht f).add (actualInteriorOperator_tendsto hq hQ ht g)

lemma actual_interior_markov_smul {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (c : ℝ) (f : FrontContinuumObs) :
    actualInteriorOperator hq hQ ht (c • f)=c • actualInteriorOperator hq hQ ht f := by
  apply tendsto_nhds_unique (actualInteriorOperator_tendsto hq hQ ht (c • f))
  simpa only [map_smul] using (actualInteriorOperator_tendsto hq hQ ht f).const_smul c

lemma actual_interior_markov_neg {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) :
    actualInteriorOperator hq hQ ht (-f)= -actualInteriorOperator hq hQ ht f := by
  have E (g : FrontContinuumObs) : (-1:ℝ) • g = -g := by
    ext x
    change (-1:ℝ)*g x = -g x
    ring
  simpa only [E] using actual_interior_markov_smul hq hQ ht (-1) f

lemma actual_interior_markov_sub {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f g : FrontContinuumObs) :
    actualInteriorOperator hq hQ ht (f-g)=actualInteriorOperator hq hQ ht f-actualInteriorOperator hq hQ ht g := by
  simp only [sub_eq_add_neg,actual_interior_markov_add,actual_interior_markov_neg]

lemma actual_interior_markov_positive {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) (hf : ∀ x,0≤f x) (x : State) :
    0≤actualInteriorOperator hq hQ ht f x := by
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((BoundedContinuousFunction.continuous_eval_const (x:=x)).continuousAt.tendsto.comp
      (actualInteriorOperator_tendsto hq hQ ht f))
  intro N
  exact finiteInteriorSemigroup_positive N hq hQ ht _ (fun u=>hf (extendState N u)) _

lemma actual_interior_markov_one {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) :
    actualInteriorOperator hq hQ ht (1:FrontContinuumObs)=1 := by
  apply tendsto_nhds_unique (actualInteriorOperator_tendsto hq hQ ht (1:FrontContinuumObs))
  convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:FrontContinuumObs)) atTop (𝓝 1)) using 1
  funext N
  ext x
  exact finiteInteriorSemigroup_one N q t (restrictState N x)

lemma actual_interior_markov_zero_time {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (f : FrontContinuumObs) : actualInteriorOperator hq hQ (le_refl (0:ℝ)) f=f := by
  apply tendsto_nhds_unique (actualInteriorOperator_tendsto hq hQ le_rfl f)
  convert truncateObservable_norm_limit f using 1
  funext N
  ext x
  change finiteInteriorSemigroup N q 0 (f ∘ extendState N) (restrictState N x) =
    f (extendState N (restrictState N x))
  unfold finiteInteriorSemigroup
  simp

#print axioms actual_interior_markov_zero_time
end FA1FFront
