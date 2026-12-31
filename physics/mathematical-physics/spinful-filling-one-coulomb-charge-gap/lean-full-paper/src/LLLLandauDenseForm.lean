import LLLLandauTileTwist
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology ENNReal InnerProductSpace

def landauH1Value (L : ℝ) : landauH1Submodule L →ₗ[ℂ] LandauL2 L where
  toFun z := z.1.1
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

theorem landauH1_value_injective {L : ℝ} (hL : 0<L) :
    Function.Injective (landauH1Value L) := landau_closed_graph_injective hL

theorem landauH1_range_orthogonal_zero {L : ℝ} {M : ℕ} (hL : 0<L)
    (harea : L^2=2*Real.pi*(M:ℝ)) {u : LandauL2 L}
    (hu : ∀ z : landauH1Submodule L, ⟪landauH1Value L z,u⟫_ℂ=0) :
    u=0 := by
  have hI := ((Lp.memLp u).integrable (by norm_num)).locallyIntegrable
  have hOpen : IsOpen (landauInterior L) := isOpen_Ioo.prod isOpen_Ioo
  have hAE : ∀ᵐ p ∂landauSquareMeasure L, p∈landauInterior L → u p=0 := by
    apply hOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hI.locallyIntegrableOn _)
    intro g hg hgc hs
    let f : ℝ × ℝ → ℂ := fun p => g p
    have hf : ContDiff ℝ 2 f := Complex.ofRealCLM.contDiff.comp
      (hg.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top)))
    have hfS : Function.support f ⊆ landauInterior L := by
      intro p hp
      apply hs
      apply subset_tsupport
      exact fun H=>hp (by simp [f,H])
    let F := landauTile L f
    have hF := landau_tile_smooth hL hf hfS
    have hT := landau_tile_twisted harea f
    let z : landauH1Submodule L := ⟨landauGraph L F,subset_closure ⟨F,hF,hT,rfl⟩⟩
    have H := hu z
    change ⟪landauToLp L F,u⟫_ℂ=0 at H
    rw [MeasureTheory.L2.inner_def] at H
    have E : (∫ p, g p • u p ∂landauSquareMeasure L) =
        ∫ p, ⟪landauToLp L F p,u p⟫_ℂ ∂landauSquareMeasure L := by
      apply integral_congr_ae
      filter_upwards [landau_ToLp_ae (landau_square_memLp hF.continuous L),landau_interior_ae L] with p hp hpi
      have K : landauTile L f p=f p := landau_tile_agrees_interior hL hfS hpi
      rw [hp,K]
      simp [f,RCLike.inner_apply,Complex.real_smul,mul_comm]
    exact E.trans H
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hAE,landau_interior_ae L] with p hp hm
  exact hp hm

theorem landauH1_value_dense {L : ℝ} {M : ℕ} (hL : 0<L) (harea : L^2=2*Real.pi*(M:ℝ)) :
    DenseRange (landauH1Value L) := by
  let K := (LinearMap.range (landauH1Value L)).topologicalClosure
  haveI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hK : Kᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro u hu
    apply (Submodule.mem_bot ℂ).mpr
    apply landauH1_range_orthogonal_zero hL harea
    intro z
    exact (K.mem_orthogonal _).mp hu _ (Submodule.le_topologicalClosure _ ⟨z,rfl⟩)
  have HK := Submodule.orthogonal_eq_bot_iff.mp hK
  rw [denseRange_iff_closure_range]
  change (K : Set (LandauL2 L))=univ
  rw [HK]
  rfl

#print axioms landauH1_value_dense
end
end LLLCharge
