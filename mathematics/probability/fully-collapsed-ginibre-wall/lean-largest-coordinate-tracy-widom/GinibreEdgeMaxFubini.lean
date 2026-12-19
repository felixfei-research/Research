import GinibreEdgeMaxVoid
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 3000000

def edgeUnmarkedVoidSeries (ν : Measure ℝ) (r : ℂ) (K : ℝ → ℝ → ℂ) : ℂ :=
  ∑' k : ℕ, (k.factorial:ℂ)⁻¹ * (-r)^k *
    ∫ f : Fin k → ℝ, (Matrix.of (fun i j => K (f i) (f j))).det
      ∂(Measure.pi (fun _ => ν))

theorem edge_marked_void_fubini (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (K : ℝ → ℝ → ℂ) (a : ℝ) :
    bulkFredholmSeries (μ.prod ν) (fun _ => (-1:ℂ))
      (fun x y => edgeMarkedKernel K a x.1 x.2 y.1 y.2) =
      edgeUnmarkedVoidSeries ν
        (∫ u, ((2*a*Real.exp (-2*a*u):ℝ):ℂ) ∂μ) K := by
  unfold bulkFredholmSeries edgeUnmarkedVoidSeries
  apply tsum_congr
  intro k
  unfold bulkFredholmTerm
  let D (f : Fin k → ℝ) := (Matrix.of (fun i j => K (f i) (f j))).det
  let M (u : ℝ) : ℂ := ((2*a*Real.exp (-2*a*u):ℝ):ℂ)
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k)
  have hE := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k) (fun _ => μ) (fun _ => ν)
  have h (f : Fin k → ℝ × ℝ) :
      (∏ _ : Fin k, (-1:ℂ))*
        (Matrix.of (fun i j => edgeMarkedKernel K a (f i).1 (f i).2 (f j).1 (f j).2)).det =
      (∏ i, -M ((E f).1 i))*D (E f).2 := by
    rw [edge_limiting_marks_factor,←mul_assoc,← Finset.prod_mul_distrib]
    simp only [neg_one_mul]
    rfl
  simp_rw [h]
  change MeasurePreserving E _ _ at hE
  have hs := hE.integral_comp' (fun z : (Fin k → ℝ) × (Fin k → ℝ) => (∏ i, -M (z.1 i))*D z.2)
  rw [hs,integral_prod_mul (fun u : Fin k → ℝ => ∏ i, -M (u i)) D,
    integral_fintype_prod_eq_prod (fun _ : Fin k => fun u => -M u)]
  simp only [integral_neg,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  unfold M D
  ring

lemma edge_void_on_restriction_eq_constant (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) :
    bulkFredholmSeries (bulkHalfPlane.restrict S) (edgeVoidWeight S) K =
      bulkFredholmSeries (bulkHalfPlane.restrict S) (fun _ => (-1:ℂ)) K := by
  unfold bulkFredholmSeries
  apply tsum_congr
  intro k
  unfold bulkFredholmTerm
  congr 1
  apply integral_congr_ae
  have hπ : ∀ᵐ f ∂(Measure.pi fun _ : Fin k => bulkHalfPlane.restrict S), ∀ i, f i ∈ S := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => bulkHalfPlane.restrict S) i).ae
      (ae_restrict_mem hS)
  filter_upwards [hπ] with f hf
  simp [edgeVoidWeight,hf]

lemma edge_normal_mark_box_mass (a U : ℝ) (ha : 0 < a) (hU : 0 ≤ U) :
    (∫ u, ((2*a*Real.exp (-2*a*u):ℝ):ℂ) ∂((volume : Measure ℝ).restrict (Icc 0 U))) =
      ((1-Real.exp (-2*a*U):ℝ):ℂ) := by
  rw [integral_complex_ofReal]
  congr 1
  have he : (Icc 0 U : Set ℝ) =ᵐ[volume] Ioc 0 U := Ioc_ae_eq_Icc.symm
  rw [Measure.restrict_congr_set he,← intervalIntegral.integral_of_le hU]
  have hd (u : ℝ) : HasDerivAt (fun z : ℝ => -Real.exp (-2*a*z)) (2*a*Real.exp (-2*a*u)) u := by
    have h := (((hasDerivAt_id u).const_mul (-2*a)).exp).neg
    convert h using 1 <;> simp only [id_eq] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((by fun_prop : Continuous (fun u : ℝ => 2*a*Real.exp (-2*a*u))).intervalIntegrable _ _)]
  rw [mul_zero,Real.exp_zero]
  ring

lemma edge_marked_void_box (K : ℝ → ℝ → ℂ) (a U s V : ℝ) (ha : 0 < a) (hU : 0 ≤ U) :
    bulkFredholmSeries (bulkHalfPlane.restrict (Icc 0 U ×ˢ Ioc s V))
      (edgeVoidWeight (Icc 0 U ×ˢ Ioc s V))
      (fun x y => edgeMarkedKernel K a x.1 x.2 y.1 y.2) =
      edgeUnmarkedVoidSeries (volume.restrict (Ioc s V)) ((1-Real.exp (-2*a*U):ℝ):ℂ) K := by
  rw [edge_void_on_restriction_eq_constant _ (measurableSet_Icc.prod measurableSet_Ioc)]
  unfold bulkHalfPlane
  rw [← Measure.prod_restrict]
  have hu : ((volume : Measure ℝ).restrict (Ioi 0)).restrict (Icc 0 U) =
      volume.restrict (Icc 0 U) := by
    rw [Measure.restrict_restrict measurableSet_Icc]
    apply Measure.restrict_congr_set
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hx
    apply propext
    change (x ∈ Icc 0 U ∧ 0 < x) ↔ x ∈ Icc 0 U
    exact and_iff_left_of_imp (fun h => lt_of_le_of_ne h.1 (Ne.symm hx))
  rw [hu,edge_marked_void_fubini,edge_normal_mark_box_mass a U ha hU]

#print axioms edge_marked_void_fubini
#print axioms edge_marked_void_box
end
end GinibreWall
