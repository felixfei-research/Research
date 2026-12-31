import GarrigueColumnDensityLimit
import LiebActualWeakJetUniqueness
import LiebActualDirichletHilbertNorm

set_option maxHeartbeats 2500000
noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "Z" => ActualH1Ambient N d H
local notation "R" => ActualH1Ambient N d ℝ

theorem actual_norm_graph_kinetic {Ω:Set X} (hΩ:IsOpen Ω) (z:Z) (hz:z∈actualH1ZeroSet Ω)
    (r:R) (hr:r∈actualH1ZeroSet Ω) (h:∀ᵐ x:X ∂volume,r.1 x=‖z.1 x‖) :
    (∑ i:I,‖r.2 i‖^2)≤∑ i:I,‖z.2 i‖^2 := by
  let F:=actualH1GraphRep Ω z hz
  have hF:=actual_H1_graph_rep_spec Ω z hz
  obtain ⟨G,hGv,hGj,hGs⟩:=actual_config_Dirichlet_Hilbert_norm Ω F hF.2.2
  have hGc:=actual_supported_graph_ambient_in_H1_zero Ω hΩ G hGs
  have he:G.ambient=r := by
    have hE:G.ambient.1=r.1 := by
      apply Lp.ext
      change (fun x=>G.ambient.1 x)=ᵐ[volume] (fun x=>r.1 x)
      exact G.valueMem.coeFn_toLp.trans (by
        filter_upwards [h] with x hx
        rw [hGv]
        change ‖F.value x‖=r.1 x
        rw [hF.1,hx])
    have hEq := actual_H1_wave_projection_injective (H:=ℝ) Ω
      (a₁:=⟨G.ambient,hGc⟩) (a₂:=⟨r,hr⟩) hE
    exact congrArg Subtype.val hEq
  apply Finset.sum_le_sum
  intro i _
  rw [←Lp_square_integral_real (r.2 i),←Lp_square_integral_real (z.2 i)]
  have hR:∀ᵐ x:X ∂volume,G.jet i x=r.2 i x:=(actual_H1_ambient_class_ae G r he).2 i
  apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm (Lp.memLp (r.2 i)).aestronglyMeasurable).mp (Lp.memLp (r.2 i)))
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp (z.2 i)).aestronglyMeasurable).mp (Lp.memLp (z.2 i)))
  filter_upwards [hR] with x hx
  rw [←hx,hGj]
  change ‖inner ℝ (actualHilbertDirection (F.value x)) (F.jet i x)‖^2≤‖z.2 i x‖^2
  have hB:= (norm_inner_le_norm (𝕜:=ℝ) (actualHilbertDirection (F.value x)) (F.jet i x)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (actual_Hilbert_direction_bound (F.value x)))
  rw [hF.2.1] at hB ⊢
  exact pow_le_pow_left₀ (norm_nonneg _) hB 2

#print axioms actual_norm_graph_kinetic
end GarrigueFull
