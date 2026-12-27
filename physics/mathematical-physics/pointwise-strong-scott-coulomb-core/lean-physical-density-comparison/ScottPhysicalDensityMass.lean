import ScottDensitySumMassGeneral
import ScottNestedFixedTagCutoffs

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "X" => Space 3
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 400000

abbrev PhysicalDensityL (k n s:ℕ):=Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
abbrev PhysicalDensityA (k n s:ℕ):=actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)

/-- Local regularity measured by the actual density mass in B4. -/
def PhysicalDensityHolder (d:X→ℝ)(K:ℝ):Prop:=
  (0≤d 0 ∧ d 0≤K*(∫ x in ball (0:X) 4,d x)) ∧
  ∀ x∈ball (0:X) 1,|d x-d 0|≤K*(∫ x in ball (0:X) 4,d x)*Real.sqrt (dist x 0)

theorem actual_continuous_density_local_mass (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(u:(A).domain)
    (hu:(u:L)∈fermionicSector (tagProductIndex e idx)):
    (∫ x in ball (0:X) 4,physicalContinuousDensity e idx u x)=
      (n+1:ℝ)*∑ t:Fin s,ScottFourier.tagLocalMass (curriedIonicFieldMap e idx t (u:L)):=by
  letI:InnerProductSpace ℝ (fermionicSector (s:=s) idx):=InnerProductSpace.complexToReal
  let U:=fun t:Fin s=>curriedIonicFieldMap e idx t (u:L)
  have hd:physicalContinuousDensity e idx u=ᵐ[volume] fun x=>(n+1:ℝ)*∑ t:Fin s,‖U t x‖^2:=
    (physical_continuous_density_ae e idx u hu).symm.trans (actual_tag_density_spin_sum e idx (u:L) hu)
  exact density_sum_mass_ae (physicalContinuousDensity e idx u) U (n+1:ℝ) hd

end
end ScottKinetic
#print axioms ScottKinetic.actual_continuous_density_local_mass
