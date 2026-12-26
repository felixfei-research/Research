import LondonActualRadialIonicGreenLower
import LondonActualNeutralDefectMain

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Exact exterior average of an actual smeared Coulomb source
over a second nonoverlapping radial smear. The shell law supplied
as input is the checked R15 theorem. -/
theorem actual_london_two_radial_smears_external
    (ζ:E→ℝ)(hSupp:∀v,1≤‖v‖→ζ v=0)
    (hExterior:∀(x y:E)(r:ℝ),0 < r → r ≤ dist x y → londonSmearPotential μ ζ y r x=londonCoulombKernel x y)
    (u z:E){S T:ℝ}(hS:0<S)(hT:0<T)(hsep:S+T≤dist u z)(w:ℝ):
    londonSmoothedComponent μ ζ T (fun v=>w*londonSmearPotential μ ζ z S v) u=
      w*londonCoulombKernel u z:=by
  have hEq:(fun v=>londonBlob ζ u T v*(w*londonSmearPotential μ ζ z S v))=
    fun v=>w*(londonBlob ζ u T v*londonCoulombKernel z v):=by
    funext v
    by_cases hv:v∈ball u T
    · have hsz:S≤dist v z:=by
        have A:=dist_triangle u v z
        have B:=mem_ball.mp hv
        rw [dist_comm v u] at B
        linarith
      rw [hExterior v z S hS hsz]
      unfold londonCoulombKernel
      rw [norm_sub_rev v z]
      ring
    · simp [actual_london_blob_support ζ u hT hSupp v hv]
  unfold londonSmoothedComponent
  rw [hEq,integral_const_mul]
  change w*londonSmearPotential μ ζ u T z=w*londonCoulombKernel u z
  rw [hExterior z u T hT (by rw [dist_comm];linarith)]
  unfold londonCoulombKernel
  rw [norm_sub_rev z u]

/-- Exterior scalar ground compression exactly vanishes for a
signed remote source, when the physical radial ground probability
density extended by zero equals a normalized radial blob η.
The shell laws are proved by R15 for C¹ compact η and ζ. -/
theorem actual_london_remote_ground_zero
    (hDim:Module.finrank ℝ E=3)(ζ η:E→ℝ)
    (hSupp:∀v,1≤‖v‖→ζ v=0)(hSuppη:∀v,1≤‖v‖→η v=0)
    (hExterior:∀(x y:E)(r:ℝ),0 < r → r ≤ dist x y → londonSmearPotential μ ζ y r x=londonCoulombKernel x y)
    (hExteriorη:∀(x y:E)(r:ℝ),0 < r → r ≤ dist x y → londonSmearPotential μ η y r x=londonCoulombKernel x y)
    (hηI:Integrable η μ)(hMassη:(∫x,η x ∂μ)=1)(hηpos:∀x,0≤η x)
    {Bη:ℝ}(hBη:0≤Bη)(hCapη:∀x,η x≤Bη)(hη:Continuous η)
    (y z:E){S T ell:ℝ}(hS:0<S)(hT:0<T)(hEll:0<ell)
    (hsep:S+T+ell≤dist y z)(w:ℝ)(g:E→ℝ)
    (hgEq:∀x∈ball (0:E) ell,(g x)^2=londonBlob η 0 ell x):
    londonCellGroundScalar μ ζ (fun v=>w*londonSmearPotential μ ζ z S v) T ell y g=0:=by
  let Φ:=fun v=>w*londonSmearPotential μ ζ z S v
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
  have hEq: (∫x in ball (0:E) ell,londonPhysicalDefectPotential μ ζ Φ T y x*(g x)^2 ∂μ)=
      ∫x in ball (0:E) ell,w*(londonCoulombKernel y z-londonCoulombKernel (y+x) z)*londonBlob η 0 ell x ∂μ:=by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    change londonPhysicalDefectPotential μ ζ Φ T y x*(g x)^2=w*(londonCoulombKernel y z-londonCoulombKernel (y+x) z)*londonBlob η 0 ell x
    rw [hMain x hx,hgEq x hx]
  rw [hEq]
  have hSupport(x:E)(hx:x∉ball (0:E) ell):w*(londonCoulombKernel y z-londonCoulombKernel (y+x) z)*londonBlob η 0 ell x=0:=by
    rw [actual_london_blob_support η 0 hEll hSuppη x hx,mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hSupport]
  have hI:=actual_london_blob_integrable μ η (0:E) hEll hηI
  have hK(x:E):londonCoulombKernel (y+x) z=londonCoulombKernel (z-y) x:=by
    unfold londonCoulombKernel
    rw [show y+x-z= -(z-y-x) by abel,norm_neg]
  simp_rw [hK]
  have HI:Integrable (fun x=>londonBlob η (0:E) ell x*londonCoulombKernel (z-y) x) μ:=
    (actual_london_smear_potential_bound μ hDim η hη.measurable hηI hMassη hηpos hBη hCapη (z-y) 0 hEll).1
  have HH:(fun x=>w*(londonCoulombKernel y z-londonCoulombKernel (z-y) x)*londonBlob η 0 ell x)=
      fun x=>w*(londonBlob η 0 ell x*londonCoulombKernel y z-londonBlob η 0 ell x*londonCoulombKernel (z-y) x):=by
    funext x;ring
  rw [HH,integral_const_mul,integral_sub (hI.mul_const _) HI,integral_mul_const,actual_london_blob_mass μ hDim η 0 hEll,hMassη,one_mul]
  change w*(londonCoulombKernel y z-londonSmearPotential μ η 0 ell (z-y))=0
  rw [hExteriorη (z-y) 0 ell hEll (by
    rw [dist_zero_right,←dist_eq_norm,dist_comm]
    linarith)]
  unfold londonCoulombKernel
  rw [sub_zero,norm_sub_rev y z,_root_.sub_self,mul_zero]

#print axioms actual_london_two_radial_smears_external
#print axioms actual_london_remote_ground_zero
end
end LondonLower
