import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic
open Set Filter Topology
open scoped ENNReal
namespace WiredTransfer

abbrev L2 (A : Type*) := lp (fun _ : A=>ℝ) (2:ℝ≥0∞)

structure Network (V E : Type*) [DecidableEq V] where
  head : E→V
  tail : E→V
  conductance : E→ℝ
  positive : ∀ e,0<conductance e
  incidentSummable : ∀ v,Summable (fun e=>if head e=v ∨ tail e=v then conductance e else 0)

variable {V E : Type*} [DecidableEq V]

noncomputable def edgeGrad (N : Network V E) (u : V→ℝ) (e : E) : ℝ :=
  Real.sqrt (N.conductance e)*(u (N.head e)-u (N.tail e))

noncomputable def vertexEval (A : Type*) (v : A) : L2 A →L[ℝ] ℝ :=
  (show L2 A →ₗ[ℝ] ℝ from
    { toFun:=fun x=>x v
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }).mkContinuous 1 (fun x=>by
        rw [one_mul]
        exact lp.norm_apply_le_norm (by norm_num) x v)

@[simp] theorem vertexEval_apply (A : Type*) (v : A) (x : L2 A) : vertexEval A v x=x v := rfl

noncomputable def graph (N : Network V E) : Submodule ℝ (L2 V × L2 E) where
  carrier := {z | ∀ e,z.2 e=edgeGrad N z.1 e}
  zero_mem' := by simp [edgeGrad]
  add_mem' := by
    intro a b ha hb e
    change a.2 e+b.2 e=Real.sqrt (N.conductance e)*
      (a.1 (N.head e)+b.1 (N.head e)-(a.1 (N.tail e)+b.1 (N.tail e)))
    rw [ha e,hb e]
    unfold edgeGrad
    ring
  smul_mem' := by
    intro c a ha e
    change c*a.2 e=Real.sqrt (N.conductance e)*(c*a.1 (N.head e)-c*a.1 (N.tail e))
    rw [ha e]
    unfold edgeGrad
    ring

theorem graph_closed (N : Network V E) : IsClosed (graph N : Set (L2 V×L2 E)) := by
  have h (e : E) : Continuous (fun z : L2 V×L2 E => edgeGrad N z.1 e) :=
    continuous_const.mul (((vertexEval V (N.head e)).continuous.comp continuous_fst).sub
      ((vertexEval V (N.tail e)).continuous.comp continuous_fst))
  change IsClosed {z : L2 V×L2 E | ∀ e,z.2 e=edgeGrad N z.1 e}
  rw [show {z : L2 V×L2 E | ∀ e,z.2 e=edgeGrad N z.1 e} =
      ⋂ e, {z : L2 V×L2 E | z.2 e=edgeGrad N z.1 e} by ext z; simp]
  exact isClosed_iInter (fun e=>isClosed_eq ((vertexEval E e).continuous.comp continuous_snd) (h e))

theorem ℓ2_summable_sq {A : Type*} (u : L2 A) : Summable (fun i=>(u i)^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using
    (lp.memℓp u).summable (by norm_num)

theorem ℓ2_mk_sq {A : Type*} (u : A→ℝ) (h : Summable (fun i=>(u i)^2)) :
    Memℓp u (2:ℝ≥0∞) := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using h

theorem ℓ2_norm_sq {A : Type*} (u : L2 A) : ‖u‖^2=∑' i,(u i)^2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num) u

end WiredTransfer
