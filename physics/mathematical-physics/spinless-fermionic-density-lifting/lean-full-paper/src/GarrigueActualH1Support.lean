import GarriguePhysicalColumnDensity
import GarrigueColumnDensityLimit

set_option maxHeartbeats 1300000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Z" => ActualH1Ambient N d H

theorem actualH1_zero_on_complement {Ω:Set X} (hΩ:MeasurableSet Ω) (z:Z) (hz:z∈actualH1ZeroSet Ω) :
    ∀ᵐ x ∂(volume:Measure X).restrict Ωᶜ,z.1 x=0 := by
  let F:=actualH1GraphRep Ω z hz
  have hF:=actual_H1_graph_rep_spec Ω z hz
  have hI:Integrable (fun x=>‖F.value x‖^2) volume:=
    (memLp_two_iff_integrable_sq_norm F.valueMem.aestronglyMeasurable).mp F.valueMem
  have hFixed:(∫ x in Ωᶜ,‖F.value x‖^2)≤0 := by
    apply ge_of_tendsto' F.approxStrong
    intro n
    obtain ⟨K,hK,hKΩ,hzero⟩:=hF.2.2 n
    have hD:Integrable (fun x=>‖F.approx n x-F.value x‖^2) volume:=
      (memLp_two_iff_integrable_sq_norm (((F.approxContinuous n).memLp_of_hasCompactSupport (F.approxCompact n)).sub F.valueMem).aestronglyMeasurable).mp (((F.approxContinuous n).memLp_of_hasCompactSupport (F.approxCompact n)).sub F.valueMem)
    calc
      _=(∫ x in Ωᶜ,‖F.approx n x-F.value x‖^2) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hΩ.compl] with x hx
        have hnx:x∉K:=fun h=>hx (hKΩ h)
        rw [(hzero x hnx).1,zero_sub,norm_neg]
      _≤_:=setIntegral_le_integral hD (Eventually.of_forall fun _=>sq_nonneg _)
  have h0:(∫ x in Ωᶜ,‖F.value x‖^2)=0:=le_antisymm hFixed (integral_nonneg fun _=>sq_nonneg _)
  have hAE:=(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _=>sq_nonneg _) hI.integrableOn).mp h0
  filter_upwards [hAE] with x hx
  rw [hF.1] at hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

#print axioms actualH1_zero_on_complement
end GarrigueFull
