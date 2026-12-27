import ScottActualContinuousDensity

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 1200000

def physicalScaleCenter (a:ℝ)(p:Space 3):Space 3:=-(a⁻¹ • p)

theorem physical_scale_coordinate {a:ℝ}(ha:0<a)(p x:Space 3):
    affineCoordinate a (physicalScaleCenter a p) x=p+a • x:=by
  simp [affineCoordinate,physicalScaleCenter,sub_neg_eq_add,smul_add,smul_smul,ha.ne',add_comm]

theorem physical_scaled_nuclei {a:ℝ}(R:Fin M→Space 3)(p:Space 3)(j:Fin M):
    scaledNuclei R a (physicalScaleCenter a p) j=a⁻¹ • (R j-p):=by
  simp [scaledNuclei,physicalScaleCenter,smul_sub,sub_eq_add_neg]

/-- Exact pointwise scaling for the canonical continuous physical
density; the affine density identity is initially a.e., then
continuous representative uniqueness gives every physical tag. -/
theorem actual_continuous_density_affine (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3){a:ℝ}(ha:0<a)(b:Space 3)
    (u v:(A).domain)(hu:(u:L)∈fermionicSector (tagProductIndex e idx))
    (hv:(v:L)∈fermionicSector (tagProductIndex e idx))
    (hva:(v:L)=affineL2Unitary ha (commonMolecularCenter (tagProductIndex e idx) b) (u:L)):
    physicalContinuousDensity e idx v=fun x=>a^3*physicalContinuousDensity e idx u (affineCoordinate a b x):=by
  have h0:=physical_continuous_density_ae e idx u hu
  have h1:=physical_continuous_density_ae e idx v hv
  have h2:=actual_tag_density_affine e idx ha b (u:L)
  rw [←hva] at h2
  have h3:∀ᵐ x ∂(volume:Measure (Space 3)),
      physicalTaggedDensity e (u:L) (affineCoordinate a b x)=
        physicalContinuousDensity e idx u (affineCoordinate a b x):=
    (affine_coordinate_quasi ha b).ae_eq_comp h0
  have he:physicalContinuousDensity e idx v=ᵐ[volume]
      (fun x=>a^3*physicalContinuousDensity e idx u (affineCoordinate a b x)):=by
    filter_upwards [h1,h2,h3] with x h1 h2 h3
    rw [←h1,h2,h3]
  have hc:Continuous (fun x=>a^3*physicalContinuousDensity e idx u (affineCoordinate a b x)):=
    continuous_const.mul ((physical_continuous_density_cont e idx u).comp
      (show Continuous (affineCoordinate a b) by unfold affineCoordinate;fun_prop))
  have he':physicalContinuousDensity e idx v=ᵐ[volume.restrict univ]
      (fun x=>a^3*physicalContinuousDensity e idx u (affineCoordinate a b x)):=by simpa only [Measure.restrict_univ] using he
  have hEq:=Measure.eqOn_open_of_ae_eq he' isOpen_univ
    (physical_continuous_density_cont e idx v).continuousOn hc.continuousOn
  exact funext (fun x=>hEq (mem_univ x))

theorem actual_continuous_density_physical_scale (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3){a:ℝ}(ha:0<a)(p:Space 3)
    (u v:(A).domain)(hu:(u:L)∈fermionicSector (tagProductIndex e idx))
    (hv:(v:L)∈fermionicSector (tagProductIndex e idx))
    (hva:(v:L)=affineL2Unitary ha (commonMolecularCenter (tagProductIndex e idx) (physicalScaleCenter a p)) (u:L)):
    physicalContinuousDensity e idx v=ScottActual.scaledDensity (physicalContinuousDensity e idx u) p a:=by
  rw [actual_continuous_density_affine e idx ha (physicalScaleCenter a p) u v hu hv hva]
  funext x
  rw [physical_scale_coordinate ha]
  rfl

end
end ScottKinetic
#print axioms ScottKinetic.actual_continuous_density_affine
#print axioms ScottKinetic.actual_continuous_density_physical_scale
