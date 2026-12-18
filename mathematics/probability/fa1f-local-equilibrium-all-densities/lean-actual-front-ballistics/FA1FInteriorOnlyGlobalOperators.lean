import FA1FInteriorOnlyShortTime
import FA1FFrontGlobalOperators
import Mathlib.Topology.ContinuousMap.Bounded.Normed
open Filter
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

lemma liftedInterior_bound (N : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : State→ℝ) {C : ℝ} (hf : ∀ x,|f x|≤C) (x : State) :
    |liftedInteriorSemigroup N q t f x|≤C := by
  let P := finiteInteriorSemigroup N q t
  let g : Obs N := f ∘ extendState N
  let u := restrictState N x
  have E : P (fun _=>C) u=C := by
    rw [show (fun _ : FiniteState N=>C) = C • (fun _=>(1:ℝ)) by funext u; simp]
    rw [map_smul,Pi.smul_apply,smul_eq_mul,finiteInteriorSemigroup_one,mul_one]
  have L : 0≤P ((fun _=>C)+g) u :=
    finiteInteriorSemigroup_positive N hq hQ ht _ (fun v=>
      show 0≤C+g v from by have H := (abs_le.mp (hf (extendState N v))).1; change -C≤g v at H; linarith) _
  have H : 0≤P ((fun _=>C)-g) u :=
    finiteInteriorSemigroup_positive N hq hQ ht _ (fun v=>sub_nonneg.mpr (abs_le.mp (hf (extendState N v))).2) _
  rw [map_add,Pi.add_apply,E] at L
  rw [map_sub,Pi.sub_apply,E] at H
  change |P g u|≤C
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def liftedInteriorLinear (N : ℕ) (q t : ℝ) : FrontContinuumObs →ₗ[ℝ] FrontContinuumObs where
  toFun f := BoundedContinuousFunction.mkOfCompact
    ⟨liftedInteriorSemigroup N q t f,liftedInteriorSemigroup_continuous N q t f⟩
  map_add' f g := by
    ext x
    change liftedInteriorSemigroup N q t (fun x=>f x+g x) x =
      liftedInteriorSemigroup N q t f x+liftedInteriorSemigroup N q t g x
    unfold liftedInteriorSemigroup
    change finiteInteriorSemigroup N q t ((f ∘ extendState N)+(g ∘ extendState N)) (restrictState N x) = _
    rw [map_add,Pi.add_apply]
  map_smul' c f := by
    ext x
    change liftedInteriorSemigroup N q t (fun x=>c*f x) x = c*liftedInteriorSemigroup N q t f x
    unfold liftedInteriorSemigroup
    change finiteInteriorSemigroup N q t (c • (f ∘ extendState N)) (restrictState N x) = _
    rw [map_smul,Pi.smul_apply,smul_eq_mul]

lemma liftedInteriorLinear_norm (N : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) : ‖liftedInteriorLinear N q t f‖≤‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
  intro x
  rw [Real.norm_eq_abs]
  exact liftedInterior_bound N hq hQ ht f (fun x=>by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x) x

def liftedInteriorOperator (N : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) :
    FrontContinuumObs →L[ℝ] FrontContinuumObs :=
  (liftedInteriorLinear N q t).mkContinuous 1 (fun f=>by simpa using liftedInteriorLinear_norm N hq hQ ht f)

end FA1FFront
