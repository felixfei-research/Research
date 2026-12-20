import FBMPositiveResolventGrowth
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Analysis.Normed.Order.Lattice

/-!
The concrete real L² nonnegative cone, with the exact norm control
needed for the positive-resolvent argument of the ordinary fBM lift.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace PositiveHurstFBM

variable {X : Type*} [MeasurableSpace X] (m : Measure X)
local notation "E" => (Lp ℝ 2 m)
local notation "End" => (E →L[ℝ] E)

def realL2PositiveCone : ClosedPositiveCone E where
  carrier := {g : E | 0 ≤ g}
  isClosed_carrier := isClosed_le continuous_const continuous_id
  zero_mem := by
    change (0 : E) ≤ 0
    exact le_rfl
  add_mem := by
    intro x y hx hy
    change 0 ≤ x+y
    have hx₀ : 0 ≤ x := hx
    have hy₀ : 0 ≤ y := hy
    exact add_nonneg hx₀ hy₀
  smul_mem := by
    intro a x ha hx
    change 0 ≤ a • x
    have hx₀ : 0 ≤ x := hx
    apply (Lp.coeFn_nonneg (a • x)).mp
    filter_upwards [Lp.coeFn_smul a x,(Lp.coeFn_nonneg x).mpr hx₀] with y hs hy
    change (0 : ℝ) ≤ (a • x : E) y
    rw [hs,Pi.smul_apply,smul_eq_mul]
    exact mul_nonneg ha hy

@[simp] theorem mem_realL2PositiveCone (x : E) :
    x ∈ (realL2PositiveCone m).carrier ↔ 0 ≤ x := by
  change (0 ≤ x) ↔ (0 ≤ x)
  rfl

theorem realL2_cone_mono {T : End} (hT : ConePreserving (realL2PositiveCone m) T) :
    Monotone T := by
  intro x y hxy
  have h := (mem_realL2PositiveCone m (y-x)).2 (sub_nonneg.mpr hxy)
  have h' : 0 ≤ T (y-x) := (mem_realL2PositiveCone m _).1 (hT _ h)
  rw [map_sub] at h'
  exact sub_nonneg.mp h'

theorem realL2_positiveOperator_abs_le {T : End}
    (hT : ConePreserving (realL2PositiveCone m) T) (x : E) :
    |T x| ≤ T |x| := by
  have h := realL2_cone_mono m hT
  change T x ⊔ -T x ≤ T |x|
  have h' : -T x ≤ T |x| := by simpa only [map_neg] using h (neg_le_abs x)
  exact sup_le (h (le_abs_self x)) h'

theorem realL2_cone_normControl :
    ConeNormControl (realL2PositiveCone m) where
  mono := by
    intro x y hx hDiff
    have hDiff' : 0 ≤ y-x := (mem_realL2PositiveCone m _).1 hDiff
    have hx' : 0 ≤ x := (mem_realL2PositiveCone m _).1 hx
    have hxy := sub_nonneg.mp hDiff'
    apply norm_le_norm_of_abs_le_abs
    rw [abs_of_nonneg hx',abs_of_nonneg (hx'.trans hxy)]
    exact hxy
  operator_bound := by
    intro T hT M hM hBound
    apply T.opNorm_le_bound hM
    intro x
    have hxAbs := (mem_realL2PositiveCone m (|x| : E)).2 (abs_nonneg x)
    have hTAbs : 0 ≤ T |x| := (mem_realL2PositiveCone m _).1 (hT _ hxAbs)
    calc
      ‖T x‖ ≤ ‖T |x|‖ :=
        norm_le_norm_of_abs_le_abs ((realL2_positiveOperator_abs_le m hT x).trans_eq
          (abs_of_nonneg hTAbs).symm)
      _ ≤ M*‖|x|‖ := hBound _ hxAbs
      _ = M*‖x‖ := by rw [norm_abs_eq_norm]

theorem realL2_positivePowerGrowth_of_subfixed
    {T : End} (hT : ConePreserving (realL2PositiveCone m) T)
    {c : ℝ} (hc : 0 < c) {x : E} (hx : x ≠ 0) (hx₀ : 0 ≤ x) (hLower : c • x ≤ T x) :
    c ≤ positivePowerGrowth T := by
  let hMono := realL2_cone_mono m hT
  have hScale {a : ℝ} (ha : 0 ≤ a) {f g : E} (h : f ≤ g) : a • f ≤ a • g := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_smul a f,Lp.coeFn_smul a g,(Lp.coeFn_le _ _).mpr h] with y hy hz hxy
    rw [hy,hz]
    exact mul_le_mul_of_nonneg_left hxy ha
  have hPow (n : ℕ) : (c^n : ℝ) • x ≤ (T^n) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← smul_smul,pow_succ',ContinuousLinearMap.mul_apply]
      have hc' := hScale (pow_nonneg hc.le n) hLower
      rw [← map_smul] at hc'
      exact hc'.trans (hMono ih)
  have hNorm (n : ℕ) : c^n ≤ ‖T^n‖ := by
    have h₀ : (c^n : ℝ) • x ∈ (realL2PositiveCone m).carrier :=
      (realL2PositiveCone m).smul_mem (pow_nonneg hc.le n) ((mem_realL2PositiveCone m _).2 hx₀)
    have h₁ := (mem_realL2PositiveCone m ((T^n) x-(c^n : ℝ) • x)).2 (sub_nonneg.mpr (hPow n))
    have h := ((realL2_cone_normControl m).mono h₀ h₁).trans ((T^n).le_opNorm x)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hc.le n)] at h
    exact (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr hx)).mp h
  apply le_csInf (positivePowerGrowthSet_nonempty T)
  intro b hb
  obtain ⟨hb₀,U,hU,hB⟩ := hb
  by_contra! hbc
  have hDiv : 1 < c/b := (lt_div_iff₀ hb₀).2 (by simpa using hbc)
  have hGrowth := tendsto_pow_atTop_atTop_of_one_lt hDiv
  obtain ⟨n,hn⟩ := (hGrowth.eventually_gt_atTop U).exists
  have hBd : (c/b)^n ≤ U := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hb₀ _)).mpr ((hNorm n).trans (hB n))
  exact (not_le_of_gt hn) hBd

#print axioms realL2_cone_normControl
#print axioms realL2_positivePowerGrowth_of_subfixed

end PositiveHurstFBM
