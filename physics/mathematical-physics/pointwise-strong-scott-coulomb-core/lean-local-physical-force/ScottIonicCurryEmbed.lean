import ScottPhysicalCoefficientProduct

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "L'" => Lp (SpinSpace n s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "P" => Lp (SpinSpace (n+1) s) 2 (Measure.prod (volume:Measure (Space (k+3))) (volume:Measure (Space 3)))
local notation "P'" => Lp (SpinSpace n s) 2 (Measure.prod (volume:Measure (Space (k+3))) (volume:Measure (Space 3)))
set_option maxHeartbeats 1000000

def ionicInclusion (idx:Fin (k+3)≃Fin n×Fin 3):fermionicSector (s:=s) idx→L[ℂ] F:=
  (fermionicSector (s:=s) idx).subtypeL

theorem ionic_inclusion_apply (idx:Fin (k+3)≃Fin n×Fin 3)(u:fermionicSector (s:=s) idx):
    ionicInclusion idx u=(u:F):=rfl

/-- The literal unprojected spin-selected product fibre equals the
embedded ionic fermionic fibre wherever the original state is antisymmetric. -/
theorem ionic_embed_product_fibre_bridge (idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s)(U:P)(V:P')
    (g:Space 3→fermionicSector (s:=s) idx)
    (hV:∀ᵐ z ∂(volume:Measure (Space (k+3))).prod (volume:Measure (Space 3)),V z=spinTagSelect t (U z))
    (hg:∀ᵐ x ∂(volume:Measure (Space 3)),∃ hU:MemLp (fun y=>spinTagSelect t (U (y,x))) 2 volume,
      ((g x:fermionicSector (s:=s) idx):F)=hU.toLp _):
    ∀ᵐ x ∂(volume:Measure (Space 3)),ionicInclusion idx (g x)=productFiberLp V x:=by
  have hSwap:MeasurePreserving (Prod.swap:Space 3×Space (k+3)→Space (k+3)×Space 3)
    (volume.prod volume) (volume.prod volume):=Measure.measurePreserving_swap
  have hV':∀ᵐ x ∂(volume:Measure (Space 3)),∀ᵐ y ∂(volume:Measure (Space (k+3))),
      V (y,x)=spinTagSelect t (U (y,x)):=
    Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae hV)
  filter_upwards [hV',hg,actual_product_memLp_slice V] with x hx hg hv
  obtain ⟨hU,hEq⟩:=hg
  rw [ionic_inclusion_apply,hEq,product_fiber_eq_toLp V x hv]
  have hx':(fun y=>V (y,x))=ᵐ[volume] (fun y=>spinTagSelect t (U (y,x))):=hx
  exact hU.toLp_congr hv hx'.symm

/-- Exact embedding of the actual ionic Bochner state into its
literal spin-selected ambient spectator L² curried field. -/
theorem physical_ionic_embed_curry (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s)(u:L)(hu:u∈fermionicSector (tagProductIndex e idx)):
    let S:=spinTagSelect (n:=n) t
    (ionicInclusion (s:=s) idx).compLpL 2 volume (curriedIonicFieldMap e idx t u)=
      physicalTaggedCurry (H:=SpinSpace n s) e (S.compLpL 2 volume u):=by
  intro S
  let U:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e u
  let V:=physicalCoordinateUnitary (H:=SpinSpace n s) e (S.compLpL 2 volume u)
  let g:=curriedIonicFieldMap e idx t u
  have h1:(fun x=>ionicInclusion (s:=s) idx (g x))=ᵐ[volume] productFiberLp V:=ionic_embed_product_fibre_bridge idx t U V g
    (physical_coefficient_product_ae e S u)
    (curried_ionic_value_actual_fiber e idx t u hu)
  have h2:physicalTaggedCurry (H:=SpinSpace n s) e (S.compLpL 2 volume u)=ᵐ[volume] productFiberLp V:=
    physical_curry_ae e V
  apply Lp.ext
  exact ((ionicInclusion (s:=s) idx).coeFn_compLpL g).trans (h1.trans h2.symm)

end
end ScottKinetic
#print axioms ScottKinetic.ionic_embed_product_fibre_bridge
#print axioms ScottKinetic.physical_ionic_embed_curry
