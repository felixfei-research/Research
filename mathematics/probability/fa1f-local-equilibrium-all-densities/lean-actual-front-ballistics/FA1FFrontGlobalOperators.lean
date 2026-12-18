import FA1FFrontCylinderDensity
import Mathlib.Topology.ContinuousMap.Bounded.Normed
open Filter
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

abbrev FrontContinuumObs := BoundedContinuousFunction State ℝ

lemma liftedFront_bound (N : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : State→ℝ) {C : ℝ} (hf : ∀ x,|f x|≤C) (x : State) :
    |liftedFrontSemigroup N q t f x|≤C := by
  let P := finiteFrontSemigroup N q t
  let g : Obs N := f ∘ extendState N
  let u := restrictState N x
  have E : P (fun _=>C) u=C := by
    rw [show (fun _ : FiniteState N=>C) = C • (fun _=>(1:ℝ)) by funext u; simp]
    rw [map_smul,Pi.smul_apply,smul_eq_mul,finiteFrontSemigroup_one,mul_one]
  have L : 0≤P ((fun _=>C)+g) u :=
    finiteFrontSemigroup_positive N hq hQ ht _ (fun v=>
      show 0≤C+g v from by have H := (abs_le.mp (hf (extendState N v))).1; change -C≤g v at H; linarith) _
  have H : 0≤P ((fun _=>C)-g) u :=
    finiteFrontSemigroup_positive N hq hQ ht _ (fun v=>sub_nonneg.mpr (abs_le.mp (hf (extendState N v))).2) _
  rw [map_add,Pi.add_apply,E] at L
  rw [map_sub,Pi.sub_apply,E] at H
  change |P g u|≤C
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def liftedFrontLinear (N : ℕ) (q t : ℝ) : FrontContinuumObs →ₗ[ℝ] FrontContinuumObs where
  toFun f := BoundedContinuousFunction.mkOfCompact
    ⟨liftedFrontSemigroup N q t f,liftedFrontSemigroup_continuous N q t f⟩
  map_add' f g := by
    ext x
    change liftedFrontSemigroup N q t (fun x=>f x+g x) x =
      liftedFrontSemigroup N q t f x+liftedFrontSemigroup N q t g x
    unfold liftedFrontSemigroup
    change finiteFrontSemigroup N q t ((f ∘ extendState N)+(g ∘ extendState N)) (restrictState N x) = _
    rw [map_add,Pi.add_apply]
  map_smul' c f := by
    ext x
    change liftedFrontSemigroup N q t (fun x=>c*f x) x = c*liftedFrontSemigroup N q t f x
    unfold liftedFrontSemigroup
    change finiteFrontSemigroup N q t (c • (f ∘ extendState N)) (restrictState N x) = _
    rw [map_smul,Pi.smul_apply,smul_eq_mul]

lemma liftedFrontLinear_norm (N : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) : ‖liftedFrontLinear N q t f‖≤‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
  intro x
  rw [Real.norm_eq_abs]
  exact liftedFront_bound N hq hQ ht f (fun x=>by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x) x

def liftedFrontOperator (N : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) :
    FrontContinuumObs →L[ℝ] FrontContinuumObs :=
  (liftedFrontLinear N q t).mkContinuous 1 (fun f=>by simpa using liftedFrontLinear_norm N hq hQ ht f)

def truncateObservable (m : ℕ) (f : FrontContinuumObs) : FrontContinuumObs :=
  BoundedContinuousFunction.mkOfCompact
    ⟨f ∘ truncateState m,f.continuous.comp (continuous_of_discreteTopology.comp
      (continuous_pi fun i=>(continuous_apply i.val)))⟩

lemma truncateObservable_norm_limit (f : FrontContinuumObs) :
    Tendsto (fun m=>truncateObservable m f) atTop (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have H := Metric.tendstoUniformly_iff.mp (truncate_continuous_uniformly f f.continuous)
  filter_upwards [H (ε/2) (by positivity)] with m hm
  have HH : dist (truncateObservable m f) f≤ε/2 :=
    (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x=>by
      change dist (f (truncateState m x)) (f x) ≤ ε/2
      rw [dist_comm]
      exact (hm x).le
  linarith

end FA1FFront
