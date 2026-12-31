import EndoActualGlobalHilbert
import EndoFiniteRowsCompact
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem endo_actual_global_compact {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ)
    {B : Submodule ℝ GradGraph} (hc : IsClosed (B : Set GradGraph))
    (hB : B≤endoMixedGlobalForm D q (printedBlockSignal q)) :
    EndoSequentialCompactLinear (E:=endoGlobalHilbertGraph B) (F:=PlaneMass) (endoGlobalMass B) := by
  letI : CompleteSpace (endoGlobalHilbertGraph B) := (endo_global_hilbert_closed hc).completeSpace_coe
  apply endo_finite_rows_compact
  intro δ hδ
  let E:=δ⁻¹^2
  have hE : 0≤E := sq_nonneg _
  obtain ⟨S,L,hS,hStrict⟩:=endo_global_spectral_rows hd hD q hE
  let K := Σ k:S,Fin (endoTileMixedCount D q E k.val)
  let e := Fintype.equivFin K
  let A := (WithLp.prodContinuousLinearEquiv 2 ℝ PlaneMass PlaneGrad).toContinuousLinearMap.comp (endoGlobalHilbertGraph B).subtypeL
  let rows : Fin (Fintype.card K)→(endoGlobalHilbertGraph B→L[ℝ]ℝ) :=
    fun i=>(L (e.symm i).1.val (e.symm i).2).comp A
  refine ⟨_,rows,fun u hu=>?_⟩
  have hU : A u∈endoMixedGlobalForm D q (printedBlockSignal q) := hB u.property
  have hRows (k : TileId q) (hk:k∈S) (i : Fin (endoTileMixedCount D q E k)) : L k i (A u)=0 := by
    have H := hu (e ⟨⟨k,hk⟩,i⟩)
    change L (e.symm (e ⟨⟨k,hk⟩,i⟩)).1.val (e.symm (e ⟨⟨k,hk⟩,i⟩)).2 (A u)=0 at H
    rw [e.symm_apply_apply] at H
    exact H
  by_cases h0 : endoGlobalMass B u=0
  · rw [h0,norm_zero];positivity
  · have H := hStrict (A u) hU h0 hRows
    change E*‖endoGlobalMass B u‖^2<‖endoGlobalGradient B u‖^2 at H
    have hN := endo_global_hilbert_norm B u
    have h1 : ‖endoGlobalGradient B u‖^2≤‖u‖^2 := by linarith [sq_nonneg ‖endoGlobalMass B u‖]
    have h2 : E*‖endoGlobalMass B u‖^2≤‖u‖^2 := H.le.trans h1
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow]
    have hh := mul_le_mul_of_nonneg_left h2 (sq_nonneg δ)
    dsimp [E] at hh
    rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ hδ.ne',one_pow,one_mul] at hh
    exact hh

#print axioms endo_actual_global_compact
end EndoConnected
