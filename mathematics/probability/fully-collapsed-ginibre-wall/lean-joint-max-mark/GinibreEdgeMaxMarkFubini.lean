import GinibreEdgeMaxMarkCompact

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 3500000

def edgeMarkDensity (a u : ℝ) : ℂ := ((2*a*Real.exp (-2*a*u):ℝ):ℂ)

def edgeFubiniMarkWeight (μ : Measure ℝ) (a : ℝ) (w : (ℝ × ℝ) → ℂ) (v : ℝ) : ℂ :=
  ∫ u, w (u,v)*edgeMarkDensity a u ∂μ

def edgeUnmarkedWeightedTerm (ν : Measure ℝ) (K : ℝ → ℝ → ℂ) (h : ℝ → ℂ) (k : ℕ) : ℂ :=
  (k.factorial:ℂ)⁻¹ * ∫ v : Fin k → ℝ,
    (∏ i, h (v i))*(Matrix.of (fun i j => K (v i) (v j))).det ∂(Measure.pi (fun _ => ν))

def edgeUnmarkedWeightedFredholm (ν : Measure ℝ) (K : ℝ → ℝ → ℂ) (h : ℝ → ℂ) : ℂ :=
  ∑' k, edgeUnmarkedWeightedTerm ν K h k

def edgeMarkProductIntegrand (a : ℝ) (K : ℝ → ℝ → ℂ) (w : (ℝ × ℝ) → ℂ)
    (k : ℕ) (f : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
  (∏ i, w (f.2 i,f.1 i)*edgeMarkDensity a (f.2 i))*
    (Matrix.of (fun i j => K (f.1 i) (f.1 j))).det

theorem edge_marked_weighted_fubini (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (K : ℝ → ℝ → ℂ) (a : ℝ) (w : (ℝ × ℝ) → ℂ)
    (hInt : ∀ k, Integrable (edgeMarkProductIntegrand a K w k)
      ((Measure.pi (fun _ : Fin k => ν)).prod (Measure.pi (fun _ : Fin k => μ)))) :
    bulkFredholmSeries (μ.prod ν) w (fun x y => edgeMarkedKernel K a x.1 x.2 y.1 y.2) =
      edgeUnmarkedWeightedFredholm ν K (edgeFubiniMarkWeight μ a w) := by
  unfold bulkFredholmSeries edgeUnmarkedWeightedFredholm
  apply tsum_congr
  intro k
  unfold bulkFredholmTerm edgeUnmarkedWeightedTerm
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k)
  have hE := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k) (fun _ => μ) (fun _ => ν)
  let D (f : Fin k → ℝ) := (Matrix.of (fun i j => K (f i) (f j))).det
  let e : ((Fin k → ℝ) × (Fin k → ℝ)) ≃ᵐ ((Fin k → ℝ) × (Fin k → ℝ)) :=
    MeasurableEquiv.prodComm
  have he (f : Fin k → ℝ × ℝ) :
      (∏ i, w (f i))*
        (Matrix.of (fun i j => edgeMarkedKernel K a (f i).1 (f i).2 (f j).1 (f j).2)).det =
      edgeMarkProductIntegrand a K w k (e (E f)) := by
    rw [edge_limiting_marks_factor,← mul_assoc,← Finset.prod_mul_distrib]
    rfl
  have hSwap := Measure.measurePreserving_swap (μ := Measure.pi (fun _ : Fin k => μ))
    (ν := Measure.pi (fun _ : Fin k => ν))
  change MeasurePreserving e _ _ at hSwap
  change MeasurePreserving E _ _ at hE
  have hE' := hSwap.comp hE
  change MeasurePreserving (E.trans e) _ _ at hE'
  have hComp := hE'.integral_comp' (edgeMarkProductIntegrand a K w k)
  change (∫ f, edgeMarkProductIntegrand a K w k (e (E f)) ∂Measure.pi (fun _ => μ.prod ν)) = _ at hComp
  simp_rw [he]
  rw [hComp,integral_prod _ (hInt k)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  unfold edgeMarkProductIntegrand edgeFubiniMarkWeight
  change (∫ y : Fin k → ℝ, (∏ i, w (y i,v i)*edgeMarkDensity a (y i))*D v ∂_) = _
  rw [integral_mul_const,integral_fintype_prod_eq_prod (fun i u => w (u,v i)*edgeMarkDensity a u)]
end
end GinibreWall
