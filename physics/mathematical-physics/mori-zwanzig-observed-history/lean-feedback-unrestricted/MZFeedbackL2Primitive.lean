import MZUnrestrictedCausalDense
import MZFeedbackOriginalResolvent
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "L2" => Lp E 2 (volume : Measure ℝ)

theorem lp_integrable_Ioc (p : L2) (t : ℝ) : IntegrableOn p (Ioc (0:ℝ) t) :=
  integrableOn_Lp_of_measure_ne_top p (by norm_num) (by simp)

theorem lp_locally_integrable (p : L2) : LocallyIntegrable p volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  exact integrableOn_Lp_of_measure_ne_top p (by norm_num) (hK.measure_lt_top.ne)

def intervalConstant (t : ℝ) : E →L[ℂ] L2 := by
  let s := Ioc (0:ℝ) t
  have hs : MeasurableSet s := measurableSet_Ioc
  have hμ : volume s ≠ ∞ := by simp [s]
  let A : E →ₗ[ℂ] L2 :=
    { toFun := indicatorConstLp 2 hs hμ
      map_add' := fun x y => (indicatorConstLp_add (c:=x) (c':=y)).symm
      map_smul' := fun c x => by
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=hμ) (c:=x),
          indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=hμ) (c:=c • x),
          Lp.coeFn_smul c (indicatorConstLp 2 hs hμ x)] with a hx hy hz
        simp only [RingHom.id_apply]
        rw [hz,Pi.smul_apply,hx,hy]
        by_cases ha : a ∈ s <;> simp [ha] }
  refine A.mkContinuous ((volume.real s)^(1/2:ℝ)) fun x => ?_
  change ‖indicatorConstLp 2 hs hμ x‖≤_
  rw [norm_indicatorConstLp (by norm_num) (by simp),ENNReal.toReal_ofNat,mul_comm]

def l2Primitive (t : ℝ) : L2 →L[ℂ] E :=
  (intervalConstant (E:=E) t).adjoint

theorem l2Primitive_apply (t : ℝ) (ht : 0≤t) (p : L2) :
    l2Primitive t p=MZRaw.prim (p : ℝ → E) t := by
  apply ext_inner_left ℂ
  intro x
  rw [l2Primitive,ContinuousLinearMap.adjoint_inner_right]
  unfold MZRaw.prim
  rw [intervalIntegral.integral_of_le ht]
  change inner ℂ (indicatorConstLp 2 measurableSet_Ioc (by simp : volume (Ioc (0:ℝ) t) ≠ ∞) x) p=_
  exact L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ measurableSet_Ioc _ x p

end MZFeedbackUnrestricted
