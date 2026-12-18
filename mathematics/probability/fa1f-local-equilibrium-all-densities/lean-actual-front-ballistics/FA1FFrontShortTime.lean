import FA1FFrontMarkovFinite
import Mathlib.Topology.UniformSpace.UniformConvergence
open Filter
open scoped Topology
noncomputable section
namespace FA1FFront

def liftedFrontSemigroup (N : ℕ) (q t : ℝ) (f : State→ℝ) (x : State) : ℝ :=
  finiteFrontSemigroup N q t (f ∘ extendState N) (restrictState N x)

lemma liftedFrontSemigroup_continuous (N : ℕ) (q t : ℝ) (f : State→ℝ) :
    Continuous (liftedFrontSemigroup N q t f) :=
  (continuous_of_discreteTopology : Continuous (finiteFrontSemigroup N q t (f ∘ extendState N))).comp
    (continuous_pi fun i=>(continuous_apply i.val))

theorem front_finite_semigroups_short_time_feller_limit (m : ℕ) (q t : ℝ) (f : State→ℝ)
    {C : ℝ} (hq : 0≤q) (hQ : q≤1) (hC : 0≤C) (hf : ∀ x,|f x|≤C)
    (hm : prefixObservable m f) (ht : 0≤t) (ht' : t<1/2) :
    TendstoUniformly (fun N=>liftedFrontSemigroup N q t f) (fullFrontTaylor m q t f) atTop ∧
      Continuous (fullFrontTaylor m q t f) ∧
      ((∀ x,0≤f x) → ∀ x,0≤fullFrontTaylor m q t f x) := by
  have H := front_finite_taylor_uniform_limit m q t f hq hQ hC hf hm
    (by rwa [abs_of_nonneg ht])
  rw [← show (fun N=>liftedFrontSemigroup N q t f)=(fun N=>finiteFrontTaylor N q t f) from by
    funext N x; exact finiteFrontSemigroup_taylor N q t f x] at H
  refine ⟨H,H.continuous (Eventually.of_forall fun N=>liftedFrontSemigroup_continuous N q t f),?_⟩
  intro hp x
  have T : Tendsto (fun N : ℕ=>liftedFrontSemigroup N q t f x) atTop (𝓝 (fullFrontTaylor m q t f x)) :=
    H.tendsto_at x
  exact ge_of_tendsto' T (fun N=>finiteFrontSemigroup_positive N hq hQ ht _ (fun u=>hp _) _)

end FA1FFront
