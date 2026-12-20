import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
Positive real resolvent for the ordinary-fBM §5 killed kernel.
The relevant radius is defined by the actual norm growth of powers;
the Neumann series for λ above it does not assume ‖T‖ < λ.
-/

noncomputable section
open Set Filter Metric
open scoped Topology BigOperators

namespace PositiveHurstFBM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "End" => (E →L[ℝ] E)

structure ClosedPositiveCone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  carrier : Set E
  isClosed_carrier : IsClosed carrier
  zero_mem : (0 : E) ∈ carrier
  add_mem : ∀ {x y : E}, x ∈ carrier → y ∈ carrier → x+y ∈ carrier
  smul_mem : ∀ {a : ℝ} {x : E}, 0 ≤ a → x ∈ carrier → a • x ∈ carrier

def ConePreserving (C : ClosedPositiveCone E) (T : End) : Prop :=
  ∀ x ∈ C.carrier, T x ∈ C.carrier

theorem ConePreserving.pow {C : ClosedPositiveCone E} {T : End}
    (hT : ConePreserving C T) (n : ℕ) : ConePreserving C (T^n) := by
  induction n with
  | zero => intro x hx; simpa using hx
  | succ n ih =>
    intro x hx
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact hT _ (ih _ hx)

theorem ConePreserving.smul_nonneg {C : ClosedPositiveCone E} {T : End}
    (hT : ConePreserving C T) {c : ℝ} (hc : 0 ≤ c) :
    ConePreserving C (c • T) := fun x hx ↦ C.smul_mem hc (hT x hx)

theorem ConePreserving.mul {C : ClosedPositiveCone E} {S T : End}
    (hS : ConePreserving C S) (hT : ConePreserving C T) : ConePreserving C (S*T) :=
  fun x hx ↦ hS _ (hT _ hx)

theorem ConePreserving.tsum_pow {C : ClosedPositiveCone E} {A : End}
    (hA : ConePreserving C A) (hSum : Summable (fun n : ℕ ↦ A^n)) :
    ConePreserving C (∑' n : ℕ, A^n) := by
  intro x hx
  let B : AddSubmonoid E :=
    { carrier := C.carrier,zero_mem' := C.zero_mem,add_mem' := C.add_mem }
  have hLim := ((ContinuousLinearMap.apply ℝ E x).continuous.continuousAt.tendsto.comp
    hSum.hasSum.tendsto_sum_nat)
  apply C.isClosed_carrier.mem_of_tendsto hLim
  refine Eventually.of_forall fun n ↦ ?_
  change (∑ i ∈ Finset.range n, A^i) x ∈ C.carrier
  rw [ContinuousLinearMap.sum_apply]
  exact B.sum_mem (fun i _ ↦ hA.pow i x hx)

theorem positiveOperator_geometric_left {A : End}
    (hSum : Summable (fun n : ℕ ↦ A^n)) :
    (1-A)*(∑' n : ℕ, A^n) = 1 := by
  let z : End := ∑' n : ℕ, A^n
  have hShift : ∑' n : ℕ, A^(n+1) = A*z := by
    simpa only [z,pow_succ'] using (hSum.tsum_mul_left A)
  have hRec : z = 1 + A*z := calc
    z = A^0 + ∑' n : ℕ, A^(n+1) := hSum.tsum_eq_zero_add
    _ = 1 + A*z := by rw [pow_zero,hShift]
  change (1-A)*z = 1
  rw [sub_mul,one_mul,sub_eq_iff_eq_add]
  exact hRec

def positivePowerGrowthSet (T : End) : Set ℝ :=
  {b | 0 < b ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖T^n‖ ≤ M*b^n}

def positivePowerGrowth (T : End) : ℝ := sInf (positivePowerGrowthSet T)

theorem positivePowerGrowthSet_nonempty (T : End) : (positivePowerGrowthSet T).Nonempty := by
  refine ⟨‖T‖+1,(by positivity),1,zero_le_one,?_⟩
  intro n
  rw [one_mul]
  cases n with
  | zero =>
    simp only [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n =>
    exact (norm_pow_le' T (Nat.succ_pos n)).trans
      (pow_le_pow_left₀ (norm_nonneg T) (by linarith) _)

theorem positivePowerGrowthSet_bddBelow (T : End) : BddBelow (positivePowerGrowthSet T) :=
  ⟨0,fun _ hx ↦ hx.1.le⟩

theorem positivePowerGrowth_nonneg (T : End) : 0 ≤ positivePowerGrowth T :=
  le_csInf (positivePowerGrowthSet_nonempty T) (fun _ hx ↦ hx.1.le)

theorem summable_powers_above_positivePowerGrowth [CompleteSpace E] (T : End)
    {a : ℝ} (ha : positivePowerGrowth T < a) :
    Summable (fun n : ℕ ↦ ((a⁻¹ : ℝ) • T)^n) := by
  have ha0 := (positivePowerGrowth_nonneg T).trans_lt ha
  obtain ⟨b,hb,hba⟩ := exists_lt_of_csInf_lt (positivePowerGrowthSet_nonempty T) ha
  obtain ⟨hb0,M,hM,hB⟩ := hb
  have hbDiv0 : 0 ≤ b/a := div_nonneg hb0.le ha0.le
  have hbDiv1 : b/a < 1 := (div_lt_iff₀ ha0).2 (by simpa using hba)
  apply ((summable_geometric_of_lt_one hbDiv0 hbDiv1).mul_left M).of_norm_bounded
  intro n
  rw [smul_pow,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ha0.le) _)]
  calc
    (a⁻¹)^n*‖T^n‖ ≤ (a⁻¹)^n*(M*b^n) :=
      mul_le_mul_of_nonneg_left (hB n) (pow_nonneg (inv_nonneg.mpr ha0.le) _)
    _ = M*(b/a)^n := by rw [div_eq_mul_inv,mul_pow]; ring

theorem positive_resolvent_above_growth [CompleteSpace E] {C : ClosedPositiveCone E} {T : End}
    (hT : ConePreserving C T) {a : ℝ} (ha : positivePowerGrowth T < a) :
    ∃ R : End, ConePreserving C R ∧ (a • (1 : End)-T)*R = 1 := by
  have ha0 := (positivePowerGrowth_nonneg T).trans_lt ha
  let A := (a⁻¹ : ℝ) • T
  let V : End := ∑' n : ℕ, A^n
  let R : End := (a⁻¹ : ℝ) • V
  have hSum : Summable (fun n : ℕ ↦ A^n) := summable_powers_above_positivePowerGrowth T ha
  have hA : ConePreserving C A := hT.smul_nonneg (inv_nonneg.mpr ha0.le)
  have hV : ConePreserving C V := hA.tsum_pow hSum
  refine ⟨R,hV.smul_nonneg (inv_nonneg.mpr ha0.le),?_⟩
  have hFac : a • (1-A) = a • (1 : End)-T := by
    rw [smul_sub,show A = (a⁻¹ : ℝ) • T from rfl,smul_smul,mul_inv_cancel₀ ha0.ne',one_smul]
  rw [← hFac,show R = (a⁻¹ : ℝ) • V from rfl,smul_mul_smul_comm,mul_inv_cancel₀ ha0.ne',one_smul]
  exact positiveOperator_geometric_left hSum

private theorem positiveOperator_summable_small [CompleteSpace E]
    (A : End) (hA : ‖A‖ < 1) : Summable (fun n : ℕ ↦ A^n) := by
  have hS : Summable (fun n : ℕ ↦ ‖A‖^n) := summable_geometric_of_lt_one (norm_nonneg A) hA
  exact hS.of_norm_bounded_eventually_nat (eventually_norm_pow_le A)

set_option maxHeartbeats 350000 in
theorem continue_positive_resolvent_down [CompleteSpace E]
    {C : ClosedPositiveCone E} {T R : End} (hR : ConePreserving C R)
    {a b : ℝ} (hab : b ≤ a) (hSmall : (a-b)*‖R‖ < 1)
    (hEq : (a • (1 : End)-T)*R = 1) :
    ∃ R' : End, ConePreserving C R' ∧ (b • (1 : End)-T)*R' = 1 := by
  let A := (a-b) • R
  have hA : ConePreserving C A := hR.smul_nonneg (sub_nonneg.mpr hab)
  have hN : ‖A‖ < 1 := (norm_smul_of_nonneg (sub_nonneg.mpr hab) R).trans_lt hSmall
  have hSum : Summable (fun n : ℕ ↦ A^n) := positiveOperator_summable_small A hN
  let V : End := ∑' n : ℕ, A^n
  have hV : ConePreserving C V := ConePreserving.tsum_pow hA hSum
  refine ⟨R*V,ConePreserving.mul hR hV,?_⟩
  have hFac : b • (1 : End)-T = (a • (1 : End)-T)-(a-b) • (1 : End) := by
    rw [sub_smul]
    abel
  have hScaled : ((a-b) • (1 : End))*R = A := by
    change ((a-b) • (1 : End))*R = (a-b) • R
    rw [smul_mul_assoc,one_mul]
  have hBase : (b • (1 : End)-T)*R = (1 : End)-A := by
    calc
      _ = ((a • (1 : End)-T)-(a-b) • (1 : End))*R := congrArg (fun Q : End ↦ Q*R) hFac
      _ = _ := by rw [sub_mul,hEq,hScaled]
  have hFinal : ((1 : End)-A)*V = 1 := positiveOperator_geometric_left hSum
  calc
    (b • (1 : End)-T)*(R*V) = ((b • (1 : End)-T)*R)*V := (mul_assoc _ _ _).symm
    _ = 1 := by rw [hBase]; exact hFinal

#print axioms summable_powers_above_positivePowerGrowth
#print axioms positive_resolvent_above_growth
#print axioms continue_positive_resolvent_down

end PositiveHurstFBM
