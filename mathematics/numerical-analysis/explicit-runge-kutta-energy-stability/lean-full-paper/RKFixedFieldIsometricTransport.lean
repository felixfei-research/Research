import RKPadFieldCompact
open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace NNReal
namespace RKFullPaper
open RKUniform
noncomputable section
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def transportField (e : E ≃ₗᵢ[ℝ] H) (f : ℝ×H→H) (z : ℝ×E) : E := e.symm (f (z.1,e z.2))

theorem transport_stage {n} (A : Tableau n) (e : E ≃ₗᵢ[ℝ] H) (t h : ℝ) (u : E) (f : ℝ×H→H) (i : Fin n) :
    e (stage A t h u (fun s x=>transportField e f (s,x)) i) = stage A t h (e u) (fun s x=>f (s,x)) i := by
  rw [stage,stage,map_add,map_smul,map_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · rw [map_smul,transportField,e.apply_symm_apply,transport_stage A e t h u f j]
  · simp
termination_by i.val

theorem transport_step {n} (A : Tableau n) (e : E ≃ₗᵢ[ℝ] H) (t h : ℝ) (u : E) (f : ℝ×H→H) :
    e (step A t h u (fun s x=>transportField e f (s,x))) = step A t h (e u) (fun s x=>f (s,x)) := by
  unfold step RKUniform.slope
  rw [map_add,map_smul,map_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change A.b i • e (e.symm (f (t+A.c i*h,e (stage A t h u (fun s x=>transportField e f (s,x)) i)))) = _
  rw [e.apply_symm_apply,transport_stage A e t h u f i]

theorem transport_properties (e : E ≃ₗᵢ[ℝ] H) (f : ℝ×H→H) (L : ℝ≥0)
    (hc : ContDiff ℝ 1 f) (hcomp : HasCompactSupport f) (hSem : ∀ t x, ⟪x,f (t,x)⟫_ℝ≤0)
    (hLip : LipschitzWith L f) :
    ContDiff ℝ 1 (transportField e f) ∧ HasCompactSupport (transportField e f) ∧
    (∀ t x, ⟪x,transportField e f (t,x)⟫_ℝ≤0) ∧ LipschitzWith L (transportField e f) := by
  let E' : (ℝ×E) ≃L[ℝ] (ℝ×H) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e.toContinuousLinearEquiv
  refine ⟨e.symm.toContinuousLinearEquiv.contDiff.comp (hc.comp E'.contDiff),?_,?_,?_⟩
  · exact (hcomp.comp_homeomorph E'.toHomeomorph).comp_left e.symm.map_zero
  · intro t x
    rw [←e.inner_map_map,transportField,e.apply_symm_apply]
    exact hSem _ _
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hLip.dist_le_mul (x.1,e x.2) (y.1,e y.2)
    simpa [transportField,Prod.dist_eq,e.dist_map] using h

end
end RKFullPaper
#print axioms RKFullPaper.transport_step
#print axioms RKFullPaper.transport_properties
