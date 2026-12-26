import LondonActualLocalGroundNewton
import LondonActualRemoteNewtonGround
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Remote smooth signed source has exactly zero compression on the
actual local Dirichlet ground state. Unlike the earlier smooth-ground
surrogate, no pointwise regularity or supplied density blob is assumed
for the ground state: radial L¹ Newton and its verified true support
are sufficient. -/
theorem actual_london_dirichlet_remote_defect_zero (hDim:Module.finrank ℝ E=3)
    (ζ:E→ℝ)(hSupp:∀v,1≤‖v‖→ζ v=0)
    (hExterior:∀(x y:E)(r:ℝ),0 < r → r ≤ dist x y→londonSmearPotential μ ζ y r x=londonCoulombKernel x y)
    (y z:E){S T ell:ℝ}(hS:0<S)(hT:0<T)(hEll:0<ell)
    (hsep:S+T+ell≤dist y z)(w:ℝ)
    (u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicDirichlet μ ell)(hMu:‖u.1‖=1)
    (hRot:∀A:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ A u=u):
    londonCellGroundScalar μ ζ (fun v=>w*londonSmearPotential μ ζ z S v) T ell y (u.1:E→ℝ)=0:=by
  let Φ:=fun v=>w*londonSmearPotential μ ζ z S v
  let ρ:=fun x:E=>(u.1 x)^2
  have hρ:Integrable ρ μ:=(Lp.memLp u.1).integrable_sq
  have hMass:(∫x:E,ρ x ∂μ)=1:=by
    unfold ρ
    simp_rw [pow_two]
    rw [london_l2_mass_pairing μ,real_inner_self_eq_norm_sq,hMu,one_pow]
  have hMain(x:E)(hx:x∈ball (0:E) ell):londonPhysicalDefectPotential μ ζ Φ T y x=
      w*(londonCoulombKernel y z-londonCoulombKernel (y+x) z):=by
    have hsep':S+T≤dist (y+x) z:=by
      have H:=dist_triangle y (y+x) z
      have H1:dist y (y+x)<ell:=by
        rw [dist_comm,dist_eq_norm,show y+x-y=x by abel,←dist_zero_right]
        exact mem_ball.mp hx
      linarith
    unfold londonPhysicalDefectPotential Φ
    rw [actual_london_two_radial_smears_external μ ζ hSupp hExterior y z hS hT (by linarith) w,
      actual_london_two_radial_smears_external μ ζ hSupp hExterior (y+x) z hS hT hsep' w]
    ring
  unfold londonCellGroundScalar
  have hEq: (∫x in ball (0:E) ell,londonPhysicalDefectPotential μ ζ Φ T y x*(u.1 x)^2 ∂μ)=
      ∫x in ball (0:E) ell,w*(londonCoulombKernel y z-londonCoulombKernel (y+x) z)*ρ x ∂μ:=by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    change londonPhysicalDefectPotential μ ζ Φ T y x*(u.1 x)^2=w*(londonCoulombKernel y z-londonCoulombKernel (y+x) z)*ρ x
    rw [hMain x hx]
  rw [hEq,←integral_indicator measurableSet_ball]
  have hFull:(∫x:E,(ball (0:E) ell).indicator (fun x=>w*(londonCoulombKernel y z-londonCoulombKernel (y+x) z)*ρ x) x ∂μ)=
      ∫x:E,w*(londonCoulombKernel y z-londonCoulombKernel (y+x) z)*ρ x ∂μ:=by
    apply integral_congr_ae
    filter_upwards [actual_london_dirichlet_zero_exterior μ ell u hu] with x hx
    by_cases h:x∈ball (0:E) ell
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,show ρ x=0 by unfold ρ;rw [hx (by simpa [mem_ball,dist_eq_norm,not_lt] using h)];simp]
      simp
  rw [hFull]
  have hK(x:E):londonCoulombKernel (y+x) z=londonCoulombKernel (z-y) x:=by
    unfold londonCoulombKernel
    rw [show y+x-z= -(z-y-x) by abel,norm_neg]
  simp_rw [hK]
  have hDist:ell<‖z-y‖:=by rw [←dist_eq_norm,dist_comm];linarith only [hsep,hS,hT]
  have HH:=actual_london_local_ground_density_newton μ hDim u hEll.le hu hMu hRot (z-y) hDist
  have hI:Integrable (fun x:E=>ρ x*londonCoulombKernel (z-y) x) μ:=HH.1
  have hE:(fun x:E=>w*(londonCoulombKernel y z-londonCoulombKernel (z-y) x)*ρ x)=
      fun x=>w*(ρ x*londonCoulombKernel y z-ρ x*londonCoulombKernel (z-y) x):=by funext x;ring
  rw [hE,integral_const_mul,integral_sub (hρ.mul_const _) hI,integral_mul_const,hMass,one_mul]
  change w*(londonCoulombKernel y z-(∫x:E,(u.1 x)^2*‖z-y-x‖⁻¹ ∂μ))=0
  rw [HH.2]
  unfold londonCoulombKernel
  rw [norm_sub_rev y z,_root_.sub_self,mul_zero]

#print axioms actual_london_dirichlet_remote_defect_zero
end
end LondonLower
