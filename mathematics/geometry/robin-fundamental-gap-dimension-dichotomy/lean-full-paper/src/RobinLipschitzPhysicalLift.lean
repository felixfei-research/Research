import RobinWeakH1Equivalence
import RobinPlaneChart
import RobinTraceApproximation
import RobinLipschitzMollifier
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1100000
theorem lipschitz_physical_H1 (K : Region 2) {f : Point 2→ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    ∃ u : H1 K,(H1Mass K u:Point 2→ℝ)=ᵐ[BulkMeasure K.carrier] f ∧
      ∀ i : Fin 2,(partialMap K.carrier i u.val:Point 2→ℝ)=ᵐ[BulkMeasure K.carrier]
        fun z=>lineDeriv ℝ f z (EuclideanSpace.single i 1) := by
  have H:=actual_euclidean_weakH1_of_compact_Lipschitz K.compactClosure K.open_carrier subset_closure hf.lipschitzOnWith
  let g (i:Fin 2) (z:Point 2):=lineDeriv ℝ f z (EuclideanSpace.single i 1)
  have hF : MemLp f 2 (BulkMeasure K.carrier):=H.1
  have hG (i:Fin 2):MemLp (g i) 2 (BulkMeasure K.carrier):=(H.2 i).1
  have hW (i:Fin 2):RobinWeakPartial 2 K.carrier f (g i) i := by
    intro φ hφ hC hIn
    have HH:=(H.2 i).2 φ hφ hC hIn
    have he (z:Point 2):lineDeriv ℝ φ z (EuclideanSpace.single i 1)=bulkPartial i φ z := by
      rw [(hφ.differentiable (by norm_num) z).lineDeriv_eq_fderiv];rfl
    simpa only [he,mul_comm] using HH
  let u : H1 K:=⟨graphTuple K (hF.toLp f) (fun i=>(hG i).toLp (g i)),weak_H1_lift K f g hF hG hW⟩
  refine ⟨u,?_,fun i=>?_⟩
  · change (massMap K.carrier u.val : Point 2→ℝ)=ᵐ[_] f
    rw [show massMap K.carrier u.val=hF.toLp f by rfl]
    exact hF.coeFn_toLp
  · rw [show partialMap K.carrier i u.val=(hG i).toLp (g i) by rfl]
    exact (hG i).coeFn_toLp
#print axioms lipschitz_physical_H1
end RobinFull
