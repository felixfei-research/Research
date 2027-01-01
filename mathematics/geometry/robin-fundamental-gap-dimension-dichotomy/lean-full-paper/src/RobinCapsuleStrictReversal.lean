import RobinCapsuleEqOne
import RobinCapsuleIntervalRootTie
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
open RobinCapsule RobinInterval
set_option maxHeartbeats 2000000
theorem actual_capsule_gap_limit (d:ℕ) {D β:ℝ} (hD:0<D) (hβ:0<β) {ε:ℕ→ℝ}
    (he:∀ n,0<ε n ∧ ε n<D/2) (ht:Tendsto ε atTop (𝓝 0)):
    Tendsto (fun n=>robinEigenvalue (capsuleActualCentered d D (ε n) (he n).1 (he n).2) β 1-
      robinEigenvalue (capsuleActualCentered d D (ε n) (he n).1 (he n).2) β 0) atTop (𝓝 (actualIntervalGap D (betaStar d β))) := by
  have H0:=capsule_fixed_index_sequence d 0 hD hβ.le he ht
  have H1:=capsule_fixed_index_sequence d 1 hD hβ.le he ht
  have hb:0<betaStar d β:=(effective_parameter_smaller (d:=d) hβ).1
  have Hr:=cap_interval_physical_roots (a:=D/2) (by positivity) hb
  rw [show 2*(D/2)=D by ring] at Hr
  change Tendsto _ _ (𝓝 (robinEigenvalue (capIntervalBody (D/2) _) (betaStar d β) 0)) at H0
  change Tendsto _ _ (𝓝 (robinEigenvalue (capIntervalBody (D/2) _) (betaStar d β) 1)) at H1
  rw [Hr.1] at H0
  rw [Hr.2] at H1
  have H:=H1.sub H0
  apply H.congr'
  exact Eventually.of_forall fun n=>by dsimp;ring
theorem actual_capsule_strict_interval_reversal (d:ℕ) {D β:ℝ} (hD:0<D) (hβ:0<β):
    ∃ ε:ℝ,∃ hε:0<ε,∃ he:ε<D/2,
      robinEigenvalue (capsuleActualCentered d D ε hε he) β 1-
      robinEigenvalue (capsuleActualCentered d D ε hε he) β 0<actualIntervalGap D β := by
  let ε:=fun n:ℕ=>D/(4*((n:ℝ)+1))
  have he (n:ℕ):0<ε n ∧ ε n<D/2:=by
    unfold ε
    refine ⟨by positivity,?_⟩
    apply (div_lt_iff₀ (by positivity:0<4*((n:ℝ)+1))).2
    nlinarith [mul_nonneg hD.le (Nat.cast_nonneg (α:=ℝ) n)]
  have ht:Tendsto ε atTop (𝓝 0):=by
    have H : Tendsto (fun n:ℕ=>D/4*(1/((n:ℝ)+1))) atTop (𝓝 0):=by simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (D/4)
    apply H.congr'
    exact Eventually.of_forall fun n=>by
      change D/4*(1/((n:ℝ)+1))=D/(4*((n:ℝ)+1))
      have Hn : (n:ℝ)+1 ≠ 0 := by positivity
      field_simp [Hn]
  have hb:=effective_parameter_smaller (d:=d) hβ
  have H:=actual_capsule_gap_limit d hD hβ he ht
  have Hgap:=actual_interval_gap_increasing hD hb.1.le hβ.le hb.2.1
  obtain ⟨n,hn⟩:=(H.eventually (gt_mem_nhds Hgap)).exists
  exact ⟨ε n,(he n).1,(he n).2,hn⟩
#print axioms actual_capsule_gap_limit
#print axioms actual_capsule_strict_interval_reversal
end RobinFull
