import ScottActualDensityScaling

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
set_option maxHeartbeats 1000000

/-- Exact sum of the squared norms of the actual ionic spin-resolved
Bochner fields is the physical one-particle density, including the
electron-count normalization. -/
theorem actual_tag_density_spin_sum (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(u:L)(hu:u∈fermionicSector (tagProductIndex e idx)):
    physicalTaggedDensity e u=ᵐ[volume]
      fun x=>(n+1:ℝ)*∑ t:Fin s,‖curriedIonicFieldMap e idx t u x‖^2:=by
  let U:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e u
  have hS:∀ᵐ x ∂(volume:Measure (Space 3)),∀ t:Fin s,
      ∃ hU:MemLp (fun y=>spinTagSelect t (U (y,x))) 2 volume,
      ((curriedIonicFieldMap e idx t u x:fermionicSector (s:=s) idx):F)=hU.toLp _:=by
    rw [Filter.eventually_all]
    exact fun t=>curried_ionic_value_actual_fiber e idx t u hu
  filter_upwards [hS] with x hx
  choose hU hEq using hx
  have hs(t:Fin s):‖curriedIonicFieldMap e idx t u x‖^2=∫ y:Space (k+3),‖spinTagSelect t (U (y,x))‖^2:=by
    change ‖((curriedIonicFieldMap e idx t u x:fermionicSector (s:=s) idx):F)‖^2=_
    rw [hEq t,l2_norm_sq_physical]
  have hi(t:Fin s):Integrable (fun y:Space (k+3)=>‖spinTagSelect t (U (y,x))‖^2):=
    (memLp_two_iff_integrable_sq_norm (hU t).1).mp (hU t)
  change (n+1:ℝ)*(∫ y:Space (k+3),‖U (y,x)‖^2)=(n+1:ℝ)*∑ t:Fin s,‖curriedIonicFieldMap e idx t u x‖^2
  simp_rw [hs]
  rw [←integral_finset_sum _ (fun t _=>hi t)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  exact (spin_tag_select_sum_norm_sq (U (y,x))).symm

end
end ScottKinetic
#print axioms ScottKinetic.actual_tag_density_spin_sum
