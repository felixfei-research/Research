import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
Continuous-clock spectral transfer. A verified discrete pure-mode
operator-norm limit extends to all nonnegative real times using the
same contractive semigroup and its strictly positive exponential mode.
This supplies the real-time step of §5, without assuming continuity
at time zero or promoting an unverified discrete spectral premise.
-/

noncomputable section
set_option maxHeartbeats 850000
open Filter Set
open scoped ENNReal NNReal Topology

namespace PositiveHurstFBM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem realTime_from_discrete_killed_spectral_limit
    (K : ℝ → E →L[ℝ] E) (P : E →L[ℝ] E)
    {a θ : ℝ} (ha : 0 < a) (hθ : 0 ≤ θ)
    (hK : ∀ s, 0 ≤ s → ‖K s‖ ≤ 1)
    (hSemi : ∀ s t, 0 ≤ s → 0 ≤ t → K (s+t) = (K s).comp (K t))
    (hMode : ∀ t, 0 ≤ t → (K t).comp P = Real.exp (-θ*t) • P)
    (hD : Tendsto (fun n : ℕ ↦ Real.exp (θ*((n : ℝ)*a)) • K ((n : ℝ)*a)) atTop (𝓝 P)) :
    Tendsto (fun s : ℝ ↦ Real.exp (θ*s) • K s) atTop (𝓝 P) := by
  let N (s : ℝ) := ⌊s/a⌋₊
  let A (s : ℝ) : ℝ := (N s : ℝ)*a
  let U (s : ℝ) := s-A s
  let D (n : ℕ) := Real.exp (θ*((n : ℝ)*a)) • K ((n : ℝ)*a)
  have hNat : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop ((n : ℝ)*a)] with s hs
    change n ≤ ⌊s/a⌋₊
    exact Nat.le_floor ((le_div_iff₀ ha).mpr hs)
  have hDb : Tendsto (fun s ↦ ‖D (N s)-P‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hD).comp hNat
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hA₀ : 0 ≤ A s := mul_nonneg (Nat.cast_nonneg _) ha.le
    have hA : A s ≤ s := (le_div_iff₀ ha).1 (Nat.floor_le (div_nonneg hs ha.le))
    have hU₀ : 0 ≤ U s := sub_nonneg.2 hA
    have hU : U s < a := by
      have hfloor : s/a < (N s : ℝ)+1 := Nat.lt_floor_add_one _
      have he := (div_lt_iff₀ ha).1 hfloor
      change s-A s < a
      unfold A
      rw [add_mul,one_mul] at he
      linarith
    have hSplit : U s + A s = s := sub_add_cancel _ _
    have hp : Real.exp (θ*U s) • (K (U s)).comp P = P := by
      rw [hMode _ hU₀,smul_smul,← Real.exp_add]
      rw [show θ*U s + -θ*U s = 0 by ring,Real.exp_zero,one_smul]
    have hF : Real.exp (θ*s) • K s =
        Real.exp (θ*U s) • (K (U s)).comp (D (N s)) := by
      apply ContinuousLinearMap.ext
      intro x
      have hSK := hSemi (U s) (A s) hU₀ hA₀
      rw [hSplit] at hSK
      rw [hSK]
      change Real.exp (θ*s) • K (U s) (K (A s) x) =
        Real.exp (θ*U s) • K (U s) (Real.exp (θ*A s) • K (A s) x)
      rw [map_smul,smul_smul,← Real.exp_add,← mul_add,hSplit]
    have hDiff : Real.exp (θ*s) • K s - P =
        Real.exp (θ*U s) • (K (U s)).comp (D (N s)-P) := by
      calc
        _ = Real.exp (θ*U s) • (K (U s)).comp (D (N s)) -
            Real.exp (θ*U s) • (K (U s)).comp P := congrArg₂ Sub.sub hF hp.symm
        _ = _ := by
          apply ContinuousLinearMap.ext
          intro x
          change
            Real.exp (θ*U s) • K (U s) (D (N s) x) - Real.exp (θ*U s) • K (U s) (P x) =
              Real.exp (θ*U s) • K (U s) (D (N s) x-P x)
          rw [map_sub,smul_sub]
    change ‖Real.exp (θ*s) • K s - P‖ ≤ Real.exp (θ*a) * ‖D (N s)-P‖
    rw [hDiff,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (θ*U s) * (‖K (U s)‖*‖D (N s)-P‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (Real.exp_nonneg _)
      _ ≤ Real.exp (θ*U s) * (1*‖D (N s)-P‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hK _ hU₀) (norm_nonneg _)) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hU.le hθ))
          (norm_nonneg _)
  · simpa only [mul_zero] using hDb.const_mul (Real.exp (θ*a))

#print axioms realTime_from_discrete_killed_spectral_limit

end PositiveHurstFBM
