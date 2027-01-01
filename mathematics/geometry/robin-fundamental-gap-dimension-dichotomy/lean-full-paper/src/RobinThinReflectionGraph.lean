import RobinThinReflection
import RobinMeasurePullLp
import RobinWeakH1Lift
import RobinClosureTransfer
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1000000
def thinReflectSign (k : ℕ) (i : Fin (k+3)) : ℝ := if i=0 then -1 else 1
theorem thin_reflect_sign_sq (k : ℕ) (i : Fin (k+3)) : thinReflectSign k i^2=1 := by unfold thinReflectSign; split <;> norm_num
theorem thin_reflect_single (k : ℕ) (i : Fin (k+3)) :
    thinReflectionCLM k (EuclideanSpace.single i (1:ℝ))=thinReflectSign k i•EuclideanSpace.single i (1:ℝ) := by
  ext j
  change thinPhysicalReflection k (EuclideanSpace.single i (1:ℝ)) j=_
  refine Fin.cases ?_ (fun r=>?_) j
  · by_cases hi : i=0
    · subst i
      simp [thin_reflection_first,thinReflectSign,PiLp.smul_apply,EuclideanSpace.single_apply]
    · simp [thin_reflection_first,thinReflectSign,PiLp.smul_apply,EuclideanSpace.single_apply,hi,Ne.symm hi]
  · by_cases hi : i=0
    · subst i
      simp [thin_reflection_tail,thinReflectSign,PiLp.smul_apply,EuclideanSpace.single_apply,Fin.succ_ne_zero]
    · simp [thin_reflection_tail,thinReflectSign,PiLp.smul_apply,hi]
theorem thin_reflect_partial (k : ℕ) {f : Point (k+3)→ℝ} (hf : ContDiff ℝ 1 f) (z : Point (k+3)) (i : Fin (k+3)) :
    bulkPartial i (f ∘ thinPhysicalReflection k) z=thinReflectSign k i*bulkPartial i f (thinPhysicalReflection k z) := by
  let R:=thinReflectionCLM k
  change bulkPartial i (f ∘ R) z=thinReflectSign k i*bulkPartial i f (R z)
  have H:=((hf.differentiable (by norm_num) (R z)).hasFDerivAt.comp z R.hasFDerivAt).fderiv
  unfold bulkPartial
  rw [H,comp_apply,thin_reflect_single,map_smul,smul_eq_mul]
def thinReflectPull (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) :
    BulkL2 (thinPhysicalRegion k D ε hD hε).carrier→L[ℝ]BulkL2 (thinPhysicalRegion k D ε hD hε).carrier :=
  measurePullCLM _ _ (thinPhysicalReflection k) (thinPhysicalReflection k).measurable (C:=1) zero_le_one
    (by simpa using (thin_reflection_bulk k D ε hD hε).map_eq)
def thinReflectGraph (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) :
    BulkGraph (thinPhysicalRegion k D ε hD hε).carrier→L[ℝ]BulkGraph (thinPhysicalRegion k D ε hD hε).carrier :=
  let K:=thinPhysicalRegion k D ε hD hε
  let P:=thinReflectPull k D ε hD hε
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((P.comp (massMap K.carrier)).prod ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (k+3)=>BulkL2 K.carrier)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun i=>thinReflectSign k i•(P.comp (partialMap K.carrier i))))))
theorem thin_reflect_mass_map (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (u : BulkGraph (thinPhysicalRegion k D ε hD hε).carrier) :
    massMap _ (thinReflectGraph k D ε hD hε u)=thinReflectPull k D ε hD hε (massMap _ u) := rfl
theorem thin_reflect_partial_map (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (u : BulkGraph (thinPhysicalRegion k D ε hD hε).carrier) (i : Fin (k+3)) :
    partialMap _ i (thinReflectGraph k D ε hD hε u)=thinReflectSign k i•thinReflectPull k D ε hD hε (partialMap _ i u) := rfl
theorem thin_reflect_pull_ae (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (u : BulkL2 (thinPhysicalRegion k D ε hD hε).carrier) :
    (thinReflectPull k D ε hD hε u : Point (k+3)→ℝ)=ᵐ[BulkMeasure (thinPhysicalRegion k D ε hD hε).carrier]
      u ∘ thinPhysicalReflection k :=
  measure_pull_ae _ _ (thinPhysicalReflection k) (thinPhysicalReflection k).measurable zero_le_one
    (by simpa using (thin_reflection_bulk k D ε hD hε).map_eq) u
theorem thin_reflect_pull_norm_sq (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (u : BulkL2 (thinPhysicalRegion k D ε hD hε).carrier) :
    ‖thinReflectPull k D ε hD hε u‖^2=‖u‖^2 := by
  unfold thinReflectPull
  simpa using measure_pull_norm_sq _ _ (thinPhysicalReflection k) (thinPhysicalReflection k).measurable
    (C:=1) zero_le_one (by simpa using (thin_reflection_bulk k D ε hD hε).map_eq) u
#print axioms thin_reflect_sign_sq
#print axioms thin_reflect_single
#print axioms thin_reflect_partial
#print axioms thin_reflect_mass_map
#print axioms thin_reflect_partial_map
#print axioms thin_reflect_pull_ae
#print axioms thin_reflect_pull_norm_sq
end RobinFull
