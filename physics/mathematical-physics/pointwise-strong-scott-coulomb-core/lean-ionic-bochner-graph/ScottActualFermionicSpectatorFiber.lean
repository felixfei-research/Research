import ScottCoefficientKineticGraph

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
set_option maxHeartbeats 1700000

/-- Fixing the tagged coordinate and applying an actual ionic electron
exchange agrees exactly with the corresponding full permutation. -/
theorem spectator_slice_exchange (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(τ:Equiv.Perm (Fin n))(y:Space (k+3))(x:Space 3):
    sliceEmbed e (electronCoordinateExchange idx τ y) x=
      electronCoordinateExchange (tagProductIndex e idx) (extendIonPerm τ) (sliceEmbed e y x):=by
  let J:=physicalCoordinateSplit e
  apply J.injective
  have h:J (sliceEmbed e y x)=(y,x):=J.apply_symm_apply _
  rw [show J (sliceEmbed e (electronCoordinateExchange idx τ y) x)=(electronCoordinateExchange idx τ y,x) from J.apply_symm_apply _]
  apply Prod.ext
  · change electronCoordinateExchange idx τ y=
      (physicalCoordinateSplit e (electronCoordinateExchange (tagProductIndex e idx) (extendIonPerm τ) (sliceEmbed e y x))).1
    rw [tagged_exchange_left e idx (extendIonPerm τ) (extend_ion_perm_zero τ),extend_ion_perm_restr]
    change _=electronCoordinateExchange idx τ (J (sliceEmbed e y x)).1
    rw [h]
  · change x=(physicalCoordinateSplit e (electronCoordinateExchange (tagProductIndex e idx) (extendIonPerm τ) (sliceEmbed e y x))).2
    rw [tagged_exchange_right e idx (extendIonPerm τ) (extend_ion_perm_zero τ)]
    change x=(J (sliceEmbed e y x)).2
    rw [h]

theorem physical_fermionic_ae (idx:Fin ((k+3)+3)≃Fin (n+1)×Fin 3)
    (u:L)(hu:u∈fermionicSector idx)(σ:Equiv.Perm (Fin (n+1))):
    ∀ᵐ x ∂volume,electronSpinExchange σ (u (electronCoordinateExchange idx σ x))=electronSign σ • u x:=by
  have h:=electron_exchange_ae idx σ u
  rw [hu σ] at h
  filter_upwards [h,Lp.coeFn_smul (electronSign σ) u] with x h1 h2
  rw [h2,Pi.smul_apply] at h1
  exact h1.symm

/-- The actual physical product field is antisymmetric under each
spectator exchange, almost everywhere on each fixed tag fibre. -/
theorem actual_spectator_exchange_ae (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(u:L)(hu:u∈fermionicSector (tagProductIndex e idx)):
    let U:=physicalCoordinateUnitary e u
    ∀ᵐ x ∂(volume:Measure (Space 3)),∀ τ:Equiv.Perm (Fin n),
      ∀ᵐ y ∂(volume:Measure (Space (k+3))),
        electronSpinExchange (extendIonPerm τ) (U (electronCoordinateExchange idx τ y,x))=
          electronSign τ • U (y,x):=by
  intro U
  have hS:MeasurePreserving (Prod.swap:Space 3×Space (k+3)→Space (k+3)×Space 3)
    (volume.prod volume) (volume.prod volume):=Measure.measurePreserving_swap
  apply ae_all_iff.mpr
  intro τ
  let σ:=extendIonPerm τ
  let R:=electronCoordinateExchange idx τ
  let T:=fun z:Space (k+3)×Space 3=>(R z.1,z.2)
  have hT:MeasurePreserving T ((volume:Measure (Space (k+3))).prod volume) (volume.prod volume):=
    R.measurePreserving.prod (MeasurePreserving.id volume)
  have hg:=physical_coordinate_unitary_ae e u
  have hx:∀ᵐ z ∂(volume:Measure (Space (k+3))).prod (volume:Measure (Space 3)),
      electronSpinExchange σ (U (T z))=electronSign τ • U z:=by
    filter_upwards [hg,hT.quasiMeasurePreserving.ae_eq_comp hg,
      (physical_coordinate_split_measure e).symm.quasiMeasurePreserving.ae
        (physical_fermionic_ae (tagProductIndex e idx) u hu σ)] with z h1 h2 h3
    change U z=u (sliceEmbed e z.1 z.2) at h1
    change U (T z)=u (sliceEmbed e (R z.1) z.2) at h2
    change electronSpinExchange σ (u (electronCoordinateExchange (tagProductIndex e idx) σ (sliceEmbed e z.1 z.2)))=
      electronSign σ • u (sliceEmbed e z.1 z.2) at h3
    rw [h1,h2,spectator_slice_exchange e idx τ,←extend_ion_perm_sign τ]
    exact h3
  exact Measure.ae_ae_of_ae_prod (hS.quasiMeasurePreserving.ae hx)

theorem actual_spin_resolved_spectator_fiber (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(u:L)(hu:u∈fermionicSector (tagProductIndex e idx)):
    let U:=physicalCoordinateUnitary e u
    ∀ᵐ x ∂(volume:Measure (Space 3)),∀ t:Fin s,
      ∃ hm:MemLp (fun y=>spinTagSelect t (U (y,x))) 2 volume,
        hm.toLp _ ∈fermionicSector idx:=by
  intro U
  filter_upwards [actual_product_memLp_slice U,actual_spectator_exchange_ae e idx u hu] with x hx hex
  intro t
  let S:=spinTagSelect (n:=n) t
  have hm:MemLp (fun y=>S (U (y,x))) 2 volume:=S.comp_memLp' hx
  refine ⟨hm,?_⟩
  let w:F:=hm.toLp _
  intro τ
  change electronExchange idx τ w=electronSign τ • w
  apply Lp.ext
  have hw:=hm.coeFn_toLp
  have hc:∀ᵐ y ∂volume,w (electronCoordinateExchange idx τ y)=S (U (electronCoordinateExchange idx τ y,x)):=
    (electronCoordinateExchange idx τ).measurePreserving.quasiMeasurePreserving.ae_eq_comp hw
  filter_upwards [electron_exchange_ae idx τ w,Lp.coeFn_smul (electronSign τ) w,hw,hc,hex τ] with y h1 h2 h3 h4 h5
  rw [h1,h2,Pi.smul_apply,h3,h4]
  rw [←spin_tag_select_exchange τ t, h5,map_smul]

end
end ScottKinetic
#print axioms ScottKinetic.spectator_slice_exchange
#print axioms ScottKinetic.actual_spectator_exchange_ae
#print axioms ScottKinetic.actual_spin_resolved_spectator_fiber
