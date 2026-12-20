import FermionicRecovery.ActualRelativeTensorChart
import FermionicRecovery.ActualReflectionRectangle

/-!
# The physical relative cube really is an interval times the transverse event
Expose one relative coordinate by a volume-preserving chart. The actual
coordinate reflection becomes ordinary t↦−t on this interval; all other
relative/spectator coordinates are unchanged. The restriction set is
transferred exactly, keeping the kinetic charge on the same cube.
-/
open MeasureTheory Set Filter Function
open scoped ContDiff
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1050000

variable (d n : ℕ)
abbrev RelativeTransverse := Fin d ⊕ PhysicalAxis d n

noncomputable def relativeCoordinateFiberChart (i : Fin (d+1)) :
    RelativeTensor d n ≃ᵐ ℝ × (RelativeTransverse d n → ℝ) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) i).prodCongr
    (MeasurableEquiv.refl (PhysicalAxis d n → ℝ))).trans
    (MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.refl ℝ).prodCongr
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : RelativeTransverse d n => ℝ)).symm))

theorem relativeCoordinateFiber_preserving (i : Fin (d+1)) :
    MeasurePreserving (relativeCoordinateFiberChart d n i)
      ((volume : Measure (Fin (d+1) → ℝ)).prod (volume : Measure (PhysicalAxis d n → ℝ)))
      (AxisTensorVol (RelativeTransverse d n)) := by
  let μ := (volume : Measure ℝ)
  let ν := (volume : Measure (Fin d → ℝ))
  let ξ := (volume : Measure (PhysicalAxis d n → ℝ))
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) i).prod
    (MeasurePreserving.id ξ)
  have h2 := measurePreserving_prodAssoc μ ν ξ
  have h3 := (MeasurePreserving.id μ).prod
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : RelativeTransverse d n => ℝ))
  exact h3.comp (h2.comp h1)

theorem relativeCoordinateFiber_fst (i : Fin (d+1)) (z : RelativeTensor d n) :
    (relativeCoordinateFiberChart d n i z).1 = z.1 i := rfl

theorem relativeCoordinateFiber_inl (i : Fin (d+1)) (z : RelativeTensor d n) (j : Fin d) :
    (relativeCoordinateFiberChart d n i z).2 (Sum.inl j) = z.1 (i.succAbove j) := rfl

theorem relativeCoordinateFiber_inr (i : Fin (d+1)) (z : RelativeTensor d n) (j : PhysicalAxis d n) :
    (relativeCoordinateFiberChart d n i z).2 (Sum.inr j) = z.2 j := rfl

noncomputable def relativeCoordinateFiberCLE (i : Fin (d+1)) :
    RelativeTensor d n ≃L[ℝ] ℝ × (RelativeTransverse d n → ℝ) :=
  ({ toEquiv := (relativeCoordinateFiberChart d n i).toEquiv
     map_add' := by
       intro z w
       change relativeCoordinateFiberChart d n i (z+w) =
         relativeCoordinateFiberChart d n i z+relativeCoordinateFiberChart d n i w
       apply Prod.ext
       · simp [relativeCoordinateFiber_fst]
       · funext j
         cases j <;> simp [relativeCoordinateFiber_inl,relativeCoordinateFiber_inr]
     map_smul' := by
       intro c z
       change relativeCoordinateFiberChart d n i (c • z) = c • relativeCoordinateFiberChart d n i z
       apply Prod.ext
       · simp [relativeCoordinateFiber_fst]
       · funext j
         cases j <;> simp [relativeCoordinateFiber_inl,relativeCoordinateFiber_inr] } :
    RelativeTensor d n ≃ₗ[ℝ] ℝ × (RelativeTransverse d n → ℝ)).toContinuousLinearEquiv

theorem relativeCoordinateFiberCLE_apply (i : Fin (d+1)) (z : RelativeTensor d n) :
    relativeCoordinateFiberCLE d n i z = relativeCoordinateFiberChart d n i z := rfl

theorem relativeCoordinateFiberCLE_symm_apply (i : Fin (d+1)) (z : ℝ × (RelativeTransverse d n → ℝ)) :
    (relativeCoordinateFiberCLE d n i).symm z = (relativeCoordinateFiberChart d n i).symm z := rfl

theorem relativeCoordinateFiber_axis (i : Fin (d+1)) :
    relativeCoordinateFiberCLE d n i (Pi.single i (1 : ℝ),0) = (1,0) := by
  rw [relativeCoordinateFiberCLE_apply]
  apply Prod.ext
  · simp [relativeCoordinateFiber_fst]
  · funext j
    cases j with
    | inl j => simp [relativeCoordinateFiber_inl,Pi.single_eq_of_ne,Fin.succAbove_ne]
    | inr j => simp [relativeCoordinateFiber_inr]

def actualRelativeTransverseBox (s : ℝ) : Set (RelativeTransverse d n → ℝ) :=
  {y | ∀ j : Fin d, y (Sum.inl j) ∈ Icc (-s) s}

theorem actualRelativeTransverseBox_measurable (s : ℝ) :
    MeasurableSet (actualRelativeTransverseBox d n s) := by
  have hEq : actualRelativeTransverseBox d n s =
      ⋂ j : Fin d, (fun y : RelativeTransverse d n → ℝ => y (Sum.inl j)) ⁻¹' Icc (-s) s := by
    ext y
    simp [actualRelativeTransverseBox]
  rw [hEq]
  exact MeasurableSet.iInter (fun j => (measurable_pi_apply (Sum.inl j)) measurableSet_Icc)

theorem actualRelativeBox_preimage (i : Fin (d+1)) (s : ℝ) :
    relativeCoordinateFiberChart d n i ⁻¹' (Icc (-s) s ×ˢ actualRelativeTransverseBox d n s) =
      relativeTensorCube (m := d+1) (Y := PhysicalAxis d n → ℝ) s := by
  ext z
  simp only [mem_preimage,mem_prod,actualRelativeTransverseBox,mem_setOf_eq,relativeCoordinateFiber_fst,
    relativeCoordinateFiber_inl,relativeTensorCube,mem_univ, and_true,mem_univ_pi,forall_true_left]
  exact (Fin.forall_iff_succAbove (P := fun j => z.1 j ∈ Icc (-s) s) i).symm

theorem actualRelativeReflection_fiber (i : Fin (d+1)) (z : RelativeTensor d n) :
    relativeCoordinateFiberChart d n i (oneRelativeReflection i z) =
      (-(relativeCoordinateFiberChart d n i z).1,(relativeCoordinateFiberChart d n i z).2) := by
  apply Prod.ext
  · simp [relativeCoordinateFiber_fst,oneRelativeReflection]
  · funext j
    cases j with
    | inl j => simp [relativeCoordinateFiber_inl,oneRelativeReflection,Fin.succAbove_ne]
    | inr j => simp [relativeCoordinateFiber_inr,oneRelativeReflection]

theorem actualRelativeWeak_firstFiber (i : Fin (d+1))
    (u a : RelativeTensor d n → ℝ)
    (hW : IsWeakDirectionalDerivative
      (μ := (volume : Measure (Fin (d+1) → ℝ)).prod (volume : Measure (PhysicalAxis d n → ℝ)))
      (Pi.single i (1:ℝ),0) u a) :
    IsFirstAxisWeakDerivative (u ∘ (relativeCoordinateFiberChart d n i).symm)
      (a ∘ (relativeCoordinateFiberChart d n i).symm) := by
  let T := relativeCoordinateFiberCLE d n i
  have hT : MeasurePreserving T
      ((volume : Measure (Fin (d+1) → ℝ)).prod (volume : Measure (PhysicalAxis d n → ℝ)))
      (AxisTensorVol (RelativeTransverse d n)) := relativeCoordinateFiber_preserving d n i
  have hA := transportWeakDerivativeCLE T hT _ _ _ hW
  have h' : IsWeakDirectionalDerivative (μ := AxisTensorVol (RelativeTransverse d n))
      ((1:ℝ),0) (u ∘ (relativeCoordinateFiberChart d n i).symm)
      (a ∘ (relativeCoordinateFiberChart d n i).symm) := by
    simpa only [T,relativeCoordinateFiber_axis,relativeCoordinateFiberCLE_symm_apply,Function.comp_apply] using hA
  intro φ hφ hK
  have hLine (z : ℝ × (RelativeTransverse d n → ℝ)) :
      deriv (fun t => φ (t,z.2)) z.1 = fderiv ℝ φ z ((1:ℝ),0) := by
    have hD : HasDerivAt (fun t : ℝ => (t,z.2)) ((1:ℝ),(0 : RelativeTransverse d n → ℝ)) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact (HasFDerivAt.comp_hasDerivAt z.1
      ((hφ.differentiable (by simp) z).hasFDerivAt) hD).deriv
  simpa only [hLine] using h' φ hφ hK

end FermionicRecovery
