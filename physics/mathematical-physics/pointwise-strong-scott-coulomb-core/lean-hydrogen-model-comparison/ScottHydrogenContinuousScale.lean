import ScottHydrogenAffineScaling
import ScottActualHydrogenDensitySeries

namespace ScottKinetic
noncomputable section
open ScottFourier ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap FourierTransform
local notation "X" => Space 3
local notation "L" => Lp ℂ 2 (volume:Measure X)
local notation "B" => actualFreeKinetic (H:=ℂ) (d:=3)
set_option maxHeartbeats 700000

theorem actual_scalar_continuous_affine {a:ℝ}(ha:0<a)(b:X)(u v:(B).domain)
    (hv:(v:L)=affineL2Unitary ha b (u:L)):
    actualTagContinuousRep v=fun x=>(affineAmplitude a 3:ℂ) • actualTagContinuousRep u (affineCoordinate a b x):=by
  have h0:=actual_tag_continuous_rep u
  have h1:=actual_tag_continuous_rep v
  have h2:=affine_unitary_ae ha b (u:L)
  rw [←hv] at h2
  have h3:(fun x=>(u:L) (affineCoordinate a b x))=ᵐ[volume]
      fun x=>actualTagContinuousRep u (affineCoordinate a b x):=
    (affine_coordinate_quasi ha b).ae_eq_comp h0.2
  have he:actualTagContinuousRep v=ᵐ[volume]
      fun x=>(affineAmplitude a 3:ℂ) • actualTagContinuousRep u (affineCoordinate a b x):=by
    filter_upwards [h1.2,h2,h3] with x h1 h2 h3
    rw [←h1,h2,h3]
  have hc:Continuous (fun x=>(affineAmplitude a 3:ℂ) • actualTagContinuousRep u (affineCoordinate a b x)):=
    (h0.1.comp (show Continuous (affineCoordinate a b) by unfold affineCoordinate;fun_prop)).const_smul _
  have he':actualTagContinuousRep v=ᵐ[volume.restrict univ]
      fun x=>(affineAmplitude a 3:ℂ) • actualTagContinuousRep u (affineCoordinate a b x):=by
    simpa only [Measure.restrict_univ] using he
  have hEq:=Measure.eqOn_open_of_ae_eq he' isOpen_univ h1.1.continuousOn hc.continuousOn
  exact funext (fun x=>hEq (mem_univ x))

/-- Density equality at every point, not merely almost everywhere. -/
theorem hydrogen_eigen_density_affine {z:ℝ}{c:X}{a:ℝ}(ha:0<a)(b:X)
    (u:(actualHydrogenHamiltonian z c).domain)
    (v:(actualHydrogenHamiltonian (a*z) (hydrogenScaledCenter a b c)).domain)
    (hv:(v:L)=affineL2Unitary ha b (u:L)):
    hydrogenEigenDensity v=fun x=>a^3*hydrogenEigenDensity u (affineCoordinate a b x):=by
  unfold hydrogenEigenDensity
  rw [actual_scalar_continuous_affine ha b (hydrogenFreeDom u) (hydrogenFreeDom v) hv]
  funext x
  rw [norm_smul,mul_pow]
  have hA:‖(affineAmplitude a 3:ℂ)‖^2=a^3:=by simp [Complex.norm_real,affineAmplitude,Real.sq_sqrt (by positivity:0≤a^3)]
  rw [hA]

end
end ScottKinetic
#print axioms ScottKinetic.actual_scalar_continuous_affine
#print axioms ScottKinetic.hydrogen_eigen_density_affine
