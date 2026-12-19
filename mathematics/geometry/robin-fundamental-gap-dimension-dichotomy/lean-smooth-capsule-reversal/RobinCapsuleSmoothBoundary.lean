import RobinCapsuleEllipsoids
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace

noncomputable section
namespace RobinCapsule

def HasSmoothBoundary {d : ℕ} (Ω : Set (Ambient d)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ f : Ambient d→ℝ, ContDiff ℝ ⊤ f ∧ f x=0 ∧ fderiv ℝ f x≠0 ∧
    ∃ U∈𝓝 x, ∀ y∈U, y∈Ω ↔ f y<0

theorem quadratic_level_expansion {d : ℕ} (A : Ambient d →ₗ[ℝ] Ambient d)
    (x v : Ambient d) (t : ℝ) :
    ‖A (x+t•v)‖^2=‖A x‖^2+(2 * inner ℝ (A x) (A v))*t+‖A v‖^2*t^2 := by
  rw [map_add,map_smul,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs]
  rw [mul_pow,sq_abs]
  ring

theorem quadratic_level_smooth {d : ℕ} (A : Ambient d →ₗ[ℝ] Ambient d) :
    ContDiff ℝ ⊤ (fun x => ‖A x‖^2) :=
  (contDiff_norm_sq ℝ).comp A.toContinuousLinearMap.contDiff

theorem quadratic_level_line_derivatives {d : ℕ} (A : Ambient d →ₗ[ℝ] Ambient d)
    (x v : Ambient d) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ‖A (x+r•v)‖^2)
      (2 * inner ℝ (A x) (A v) + 2*‖A v‖^2*t) t := by
  simp_rw [quadratic_level_expansion]
  convert (((hasDerivAt_id t).const_mul (2 * inner ℝ (A x) (A v))).const_add (‖A x‖^2)).add
    (((hasDerivAt_id t).pow 2).const_mul (‖A v‖^2)) using 1 <;> simp [id] <;> ring

theorem quadratic_positive_directions {d : ℕ} (A : Ambient d →ₗ[ℝ] Ambient d)
    (hA : Function.Injective A) (x : Ambient d) :
    (∀ v : Ambient d, v≠0 → 0<2*‖A v‖^2) ∧
    (‖A x‖^2=1 → HasDerivAt (fun r : ℝ => ‖A (x+r•x)‖^2) 2 0) := by
  constructor
  · intro v hv
    have hv' : A v ≠ 0 := fun hz => hv (hA (hz.trans A.map_zero.symm))
    positivity
  · intro hx
    simpa [real_inner_self_eq_norm_sq,hx] using quadratic_level_line_derivatives A x x 0

/-- The classical exterior parallel-body regularity theorem, specialized
here to a positive-definite quadratic sublevel. It is only a smooth
hypersurface (local defining-function) result, not Robin analysis. -/
def QuadraticParallelBodyRegularity (d : ℕ) : Prop :=
  ∀ (A : Ambient d →ₗ[ℝ] Ambient d) (ε : ℝ), 0<ε →
    ContDiff ℝ ⊤ (fun x => ‖A x‖^2) →
    (∀ v, v≠0 → 0<2*‖A v‖^2) →
    (∀ x, ‖A x‖^2=1 → HasDerivAt (fun r : ℝ => ‖A (x+r•x)‖^2) 2 0) →
    HasSmoothBoundary ((A ⁻¹' closedBall 0 1) + ball 0 ε)

theorem rounded_capsule_smooth_boundary {d : ℕ} (R : QuadraticParallelBodyRegularity d)
    {s ε δ : ℝ} (hs : 0<s) (hε : 0<ε) (hδ : 0<δ) :
    HasSmoothBoundary (roundedCapsule d s ε δ) := by
  let A := squashMap d s δ
  have hA : Function.Injective A := squashMap_injective hs hδ
  unfold roundedCapsule
  rw [ellipsoid_eq_preimage hδ]
  exact R A ε hε (quadratic_level_smooth A)
    (fun v hv => (quadratic_positive_directions A hA 0).1 v hv)
    (fun x hx => (quadratic_positive_directions A hA x).2 hx)

#print axioms rounded_capsule_smooth_boundary
end RobinCapsule
