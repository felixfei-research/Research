import EndoMixedModeCompleteness
import Mathlib.Analysis.InnerProductSpace.l2Space
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

theorem endo_modes_span_dense {a b : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool) :
    (Submodule.span ℝ (range (endoModeLp a b s t))).topologicalClosure=⊤ := by
  let K := (Submodule.span ℝ (range (endoModeLp a b s t))).topologicalClosure
  haveI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have HK : Kᗮ=⊥ := by
    apply le_antisymm _ bot_le
    intro u hu
    rw [Submodule.mem_bot]
    apply endo_all_modes_unique ha hb s t u
    intro k
    exact (Submodule.mem_orthogonal K u).mp hu _ (Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self k)))
  exact Submodule.orthogonal_eq_bot_iff.mp HK

def endoModeBasis {a b : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool) :
    HilbertBasis (ℕ×ℕ) ℝ (EndoRectL2 a b) :=
  HilbertBasis.mk (endo_rectMode_orthonormal ha hb s t) (endo_modes_span_dense ha hb s t).ge

theorem endo_modeBasis_eq {a b : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool) (k : ℕ×ℕ) :
    endoModeBasis ha hb s t k=endoModeLp a b s t k := by
  unfold endoModeBasis
  rw [HilbertBasis.coe_mk]

theorem endo_mode_parseval {a b : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool) (u : EndoRectL2 a b) :
    (∑' k, ⟪endoModeLp a b s t k,u⟫_ℝ^2)=‖u‖^2 := by
  let B := endoModeBasis ha hb s t
  have H (k : ℕ×ℕ) : B.repr u k = ⟪endoModeLp a b s t k,u⟫_ℝ := by
    rw [B.repr_apply_apply,endo_modeBasis_eq]
  simp_rw [←H]
  have K := lp.norm_rpow_eq_tsum (p:=(2:ℝ≥0∞)) (by norm_num) (B.repr u)
  simpa [Real.norm_eq_abs,sq_abs] using K.symm

#print axioms endo_modes_span_dense
#print axioms endo_mode_parseval
end EndoConnected
