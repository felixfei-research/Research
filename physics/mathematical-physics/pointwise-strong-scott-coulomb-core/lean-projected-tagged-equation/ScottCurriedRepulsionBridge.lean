import ScottPhysicalTagProductPotentials

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "G" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space (k+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 2100000

theorem remote_repulsion_exchange (idx:Fin (k+3)≃Fin n×Fin 3)(τ:Equiv.Perm (Fin n))(y:Space (k+3))(x:Space 3):
    remoteRepulsion idx (electronCoordinateExchange idx τ y) x=remoteRepulsion idx y x:=by
  unfold remoteRepulsion
  simp only [electron_position_exchange]
  exact Fintype.sum_equiv τ _ _ (fun _=>rfl)

/-- If a physical product field is exchange-antisymmetric in the
spectator coordinates and its L² product is obtained by a real
spectator-invariant multiplier, the curried extracted coefficient
is exactly that multiplier on the actual fermionic fibre. -/
theorem curried_repulsion_fiber_bridge (idx:Fin (k+3)≃Fin n×Fin 3)(a:ℝ)(t:Fin s)
    (U W:Lp (SpinSpace (n+1) s) 2 (Measure.prod (volume:Measure (Space (k+3))) (volume:Measure (Space 3))))
    (g:Space 3→fermionicSector (s:=s) idx)
    (hex:∀ᵐ x ∂(volume:Measure (Space 3)),∀ τ:Equiv.Perm (Fin n),
      ∀ᵐ y ∂(volume:Measure (Space (k+3))),
        electronSpinExchange (extendIonPerm τ) (U (electronCoordinateExchange idx τ y,x))=
          electronSign τ • U (y,x))
    (hx:∀ᵐ z ∂(volume:Measure (Space (k+3))).prod (volume:Measure (Space 3)),
      W z=(a*remoteRepulsion idx z.1 z.2) • U z)
    (hg:g=ᵐ[volume] fun x=>spinIonicFiberMap idx t (productFiberLp W x)):
    ∀ᵐ x ∂(volume:Measure (Space 3)),
      ∃ hm:MemLp (fun y=>(a*remoteRepulsion idx y x) • spinTagSelect t (U (y,x))) 2 volume,
        ((g x:fermionicSector (s:=s) idx):F)=hm.toLp _:=by
  let S:=spinTagSelect (n:=n) t
  have hSwap:MeasurePreserving (Prod.swap:Space 3×Space (k+3)→Space (k+3)×Space 3)
    (volume.prod volume) (volume.prod volume):=Measure.measurePreserving_swap
  have hW:=Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae hx)
  filter_upwards [hex,actual_product_memLp_slice W,hW,hg] with x hex hWm hW hCur
  let f:=fun y=>(a*remoteRepulsion idx y x) • S (U (y,x))
  have hRaw: (fun y=>S (W (y,x)))=ᵐ[volume] f:=by
    filter_upwards [hW] with y hy
    change S (W (y,x))=_
    change W (y,x)=(a*remoteRepulsion idx y x) • U (y,x) at hy
    rw [hy]
    exact S.toLinearMap.map_smul_of_tower _ _
  have hm:MemLp f 2 volume:=(S.comp_memLp' hWm).ae_eq hRaw
  let w:F:=hm.toLp _
  have hA:w∈fermionicSector idx:=by
    intro τ
    change electronExchange idx τ w=electronSign τ • w
    apply Lp.ext
    filter_upwards [electron_exchange_ae idx τ w,Lp.coeFn_smul (electronSign τ) w,hm.coeFn_toLp,
      (electronCoordinateExchange idx τ).measurePreserving.quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp,hex τ]
      with y h1 h2 h3 h4 h5
    change w (electronCoordinateExchange idx τ y) =f (electronCoordinateExchange idx τ y) at h4
    rw [h1,h2,Pi.smul_apply,h3,h4]
    change electronSpinExchange τ ((a*remoteRepulsion idx (electronCoordinateExchange idx τ y) x) • S (U (electronCoordinateExchange idx τ y,x)))=
      electronSign τ • ((a*remoteRepulsion idx y x) • S (U (y,x)))
    rw [remote_repulsion_exchange]
    let c:ℝ:=a*remoteRepulsion idx y x
    let v:=U (electronCoordinateExchange idx τ y,x)
    have hS:electronSpinExchange τ (c • S v)=c • electronSpinExchange τ (S v):=
      (electronSpinExchange τ).toLinearEquiv.toLinearMap.map_smul_of_tower c (S v)
    change electronSpinExchange τ (c • S v)=electronSign τ • (c • S (U (y,x)))
    rw [hS,←spin_tag_select_exchange τ t]
    change c • S (electronSpinExchange (extendIonPerm τ) v)=_
    rw [show electronSpinExchange (extendIonPerm τ) v=electronSign τ • U (y,x) from h5,map_smul]
    exact smul_comm _ _ _
  have hEq:S.compLpL 2 volume (productFiberLp W x)=w:=by
    rw [product_fiber_eq_toLp W x hWm,coefficient_comp_toLp]
    apply Lp.ext
    filter_upwards [(S.comp_memLp' hWm).coeFn_toLp,hm.coeFn_toLp,hRaw] with y h1 h2 h3
    rw [h1,h2]
    exact h3
  refine ⟨hm,?_⟩
  rw [hCur]
  change ((ionicFiberProjection idx (S.compLpL 2 volume (productFiberLp W x))):F)=w
  rw [hEq]
  exact congrArg Subtype.val (ionic_fiber_projection_fixes idx (⟨w,hA⟩:fermionicSector (s:=s) idx))

end
end ScottKinetic
#print axioms ScottKinetic.remote_repulsion_exchange
#print axioms ScottKinetic.curried_repulsion_fiber_bridge
