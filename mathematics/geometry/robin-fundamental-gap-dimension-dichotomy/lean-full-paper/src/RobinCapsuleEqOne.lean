import RobinCapsuleLowerLimit
import RobinCapsuleUpperLimit
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 1300000
theorem capsule_fixed_index_sequence (d k:ℕ) {D β:ℝ} (hD:0<D) (hβ:0≤β) {ε:ℕ→ℝ} (he:∀ n,0<ε n ∧ ε n<D/2)
    (ht:Tendsto ε atTop (𝓝 0)):
    Tendsto (fun n=>robinEigenvalue (capsuleActualCentered d D (ε n) (he n).1 (he n).2) β k-capShift d (ε n) β)
      atTop (𝓝 (robinEigenvalue (capIntervalBody (D/2) (by positivity)) (β*capBulk d/omegaCross d) k)) := by
  exact tendsto_order.2 ⟨fun s hs=>cap_eventual_lower_limit d k hD hβ he ht hs,fun s hs=>cap_eventual_upper_limit d k hD hβ he ht hs⟩
def capsuleShiftedPhysicalEigenvalue (d k:ℕ) (D β ε:ℝ):ℝ:=
  if h:0<ε ∧ ε<D/2 then robinEigenvalue (capsuleActualCentered d D ε h.1 h.2) β k-capShift d ε β else 0
theorem capsule_fixed_index_original_limit (d k:ℕ) {D β:ℝ} (hD:0<D) (hβ:0≤β):
    Tendsto (capsuleShiftedPhysicalEigenvalue d k D β) (𝓝[Ioo 0 (D/2)] 0)
      (𝓝 (robinEigenvalue (capIntervalBody (D/2) (by positivity)) (β*capBulk d/omegaCross d) k)) := by
  apply tendsto_iff_seq_tendsto.2
  intro ε ht
  obtain ⟨ht,hMem⟩:=tendsto_nhdsWithin_iff.1 ht
  let r:=fun n=>if ε n∈Ioo 0 (D/2) then ε n else D/4
  have hr (n:ℕ):0<r n ∧ r n<D/2:=by
    unfold r
    split_ifs with h
    · exact h
    · constructor <;> linarith
  have hEq:ε=ᶠ[atTop] r:=hMem.mono fun n hn=>by unfold r;rw [if_pos hn]
  have H:=capsule_fixed_index_sequence d k hD hβ hr (ht.congr' hEq)
  apply H.congr'
  filter_upwards [hMem] with n hn
  have hE: r n=ε n:=by unfold r;rw [if_pos hn]
  have E1:capsuleShiftedPhysicalEigenvalue d k D β (r n)=robinEigenvalue (capsuleActualCentered d D (r n) (hr n).1 (hr n).2) β k-capShift d (r n) β:=dif_pos (hr n)
  change _=capsuleShiftedPhysicalEigenvalue d k D β (ε n)
  rw [←E1,hE]
#print axioms capsule_fixed_index_sequence
#print axioms capsule_fixed_index_original_limit
end RobinFull
