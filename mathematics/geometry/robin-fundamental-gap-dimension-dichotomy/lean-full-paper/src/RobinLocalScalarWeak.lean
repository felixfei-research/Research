import FermionicReservoir.ScalarWeakFundamental
import FermionicReservoir.ScalarLocalPrimitive
import RobinBoundedPrimitive
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
namespace RobinFull
open FermionicReservoir
set_option maxHeartbeats 1150000
def IntervalLocalIntegral (I : Set ℝ) (u : ℝ→ℝ) : Prop :=
  ∀ a b : ℝ,Icc a b⊆I→IntegrableOn u (Icc a b) volume
def IntervalWeakDerivative (I : Set ℝ) (u j : ℝ→ℝ) : Prop :=
  ∀ φ : ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆I→
    (∫ x,deriv φ x*u x)=-(∫ x,φ x*j x)
theorem smooth_interval_test_support (a b : ℝ) (n : ℕ) :
    tsupport (smoothIntervalTest a b n)⊆Icc a b := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact Ioo_subset_Icc_self (by by_contra h;exact hx (smoothIntervalTest_eq_zero_of_notMem n h))
theorem smooth_interval_cutoff {a b c d : ℝ} (hac : a<c) (hdb : d<b) :
    ∃ η : ℝ→ℝ,ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η⊆Icc a b ∧
      (∀ x∈Icc c d,η x=1) := by
  obtain ⟨n,hn⟩:=exists_nat_gt (max (1/(c-a)) (1/(b-d)))
  let η:=smoothIntervalTest a b n
  refine ⟨η,smoothIntervalTest_contDiff _ _ _,smoothIntervalTest_hasCompactSupport _ _ _,
    smooth_interval_test_support _ _ _,?_⟩
  intro x hx
  have hN : 1/(c-a)≤(n:ℝ)+1:=by linarith [le_max_left (1/(c-a)) (1/(b-d))]
  have hN' : 1/(b-d)≤(n:ℝ)+1:=by linarith [le_max_right (1/(c-a)) (1/(b-d))]
  unfold η smoothIntervalTest
  rw [Real.smoothTransition.one_of_one_le (by
    have H:= (div_le_iff₀ (sub_pos.mpr hac)).mp hN
    have H':=mul_le_mul_of_nonneg_left (show c-a≤x-a by linarith [hx.1]) (show 0≤(n:ℝ)+1 by positivity)
    nlinarith),
    Real.smoothTransition.one_of_one_le (by
      have H:=(div_le_iff₀ (sub_pos.mpr hdb)).mp hN'
      have H':=mul_le_mul_of_nonneg_left (show b-d≤b-x by linarith [hx.2]) (show 0≤(n:ℝ)+1 by positivity)
      nlinarith),mul_one]
theorem local_integral_mul_cutoff {I : Set ℝ} {u η : ℝ→ℝ} (hu : IntervalLocalIntegral I u)
    (hη : Continuous η) {a b : ℝ} (hS : tsupport η⊆Icc a b) (hI : Icc a b⊆I) :
    Integrable (fun x=>η x*u x) volume := by
  have hU:=hu a b hI
  have hηB:=(isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hη.continuousOn
  obtain ⟨C,hC⟩:=hηB
  have hM : IntegrableOn (fun x=>η x*u x) (Icc a b) volume:=by
    apply hU.bdd_mul' hη.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hC x hx
  have he : (fun x=>η x*u x)=(Icc a b).indicator (fun x=>η x*u x) := by
    funext x
    by_cases hx : x∈Icc a b
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have h0:=Function.notMem_support.mp (fun h=>hx (hS (subset_tsupport _ h)))
      rw [h0,zero_mul]
  rw [he,integrable_indicator_iff measurableSet_Icc]
  exact hM
#print axioms smooth_interval_test_support
#print axioms smooth_interval_cutoff
#print axioms local_integral_mul_cutoff
end RobinFull
