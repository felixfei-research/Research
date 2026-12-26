import LondonActualRadialNewton

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I] {J:Type*} [Fintype J] [DecidableEq J]

/-- Actual normalized smooth radial charge at every positive radius
and center: both Newton comparison and exact exterior potential are
derived from the real kernel, rather than postulated. -/
theorem actual_london_radial_smear_newton
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(grad:E→E)
    (hζ:Continuous ζ)(hGrad:Continuous grad)
    (hDeriv:∀v,HasFDerivAt ζ (innerSL ℝ (grad v)) v)
    (hζI:Integrable ζ μ)(hGradI:Integrable grad μ)
    (hMass:(∫v,ζ v ∂μ)=1)(hPos:∀v,0≤ζ v)
    {B C:ℝ}(hB:0≤B)(hC:0≤C)(hBound:∀v,‖ζ v‖≤B)(hGBound:∀v,‖grad v‖≤C)
    (hSupp:∀v,1≤‖v‖→ζ v=0)(hGSupp:∀v,1≤‖v‖→grad v=0)
    (hRad:∀x y:E,‖x‖=‖y‖→ζ x=ζ y):
    (∀(x y:E)(r:ℝ),0 < r → x ≠ y → londonSmearPotential μ ζ y r x≤londonCoulombKernel x y) ∧
    (∀(x y:E)(r:ℝ),0 < r → r ≤ dist x y → londonSmearPotential μ ζ y r x=londonCoulombKernel x y):=by
  obtain ⟨hN,hE⟩:=actual_london_radial_unit_newton μ hDim ζ grad hζ hGrad hDeriv hζI hGradI hMass hPos hB hC hBound hGBound hSupp hGSupp hRad
  have hCap(z:E):ζ z≤B:=by simpa [Real.norm_of_nonneg (hPos z)] using hBound z
  have hScale(x y:E)(r:ℝ)(hr:0<r):londonSmearPotential μ ζ y r x=r⁻¹*londonUnitBlobPotential μ ζ (r⁻¹ • (x-y)):=
    (actual_london_smear_potential_scale μ hDim ζ x y hr
      (actual_london_unit_blob_potential_bound μ hDim ζ hζ.measurable hζI hMass hPos hB hCap _).1).2
  have hK(x y:E)(r:ℝ)(hr:0<r):r⁻¹*‖r⁻¹ • (x-y)‖⁻¹=londonCoulombKernel x y:=by
    unfold londonCoulombKernel
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),mul_inv,inv_inv]
    ring_nf
    rw [mul_inv_cancel₀ hr.ne']
    ring
  constructor
  · intro x y r hr hxy
    have hn:r⁻¹ • (x-y)≠0:=smul_ne_zero (inv_ne_zero hr.ne') (sub_ne_zero.mpr hxy)
    rw [hScale x y r hr,←hK x y r hr]
    exact mul_le_mul_of_nonneg_left (hN _ hn) (inv_nonneg.mpr hr.le)
  · intro x y r hr hxy
    have hn:1≤‖r⁻¹ • (x-y)‖:=by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),←dist_eq_norm,←div_eq_inv_mul]
      exact (le_div_iff₀ hr).2 (by simpa using hxy)
    rw [hScale x y r hr,hE _ hn,hK x y r hr]

/-- Physical ionic defect smearing and reserved-repulsion lower
comparison for arbitrary finite atom counts and geometry, with
the two Newton hypotheses in R8 now eliminated for smooth radial
blobs by the actual Coulomb kernel proof. -/
theorem actual_london_radial_smear_reserved_main
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(grad:E→E)
    (hζ:Continuous ζ)(hGrad:Continuous grad)
    (hDeriv:∀v,HasFDerivAt ζ (innerSL ℝ (grad v)) v)
    (hζint:Integrable ζ μ)(hGradI:Integrable grad μ)
    (hMass:(∫z,ζ z ∂μ)=1)(hPos:∀z,0≤ζ z)
    {B C:ℝ}(hB:0≤B)(hC:0≤C)(hBound:∀v,‖ζ v‖≤B)(hGBound:∀v,‖grad v‖≤C)
    (hSupp:∀z,1≤‖z‖→ζ z=0)(hGSupp:∀v,1≤‖v‖→grad v=0)
    (hRad:∀x y:E,‖x‖=‖y‖→ζ x=ζ y)
    (y:I→E)(z:J→E)(home:J→Option I)(s ell:I→ℝ){M L:ℝ}(hM:0<M)(hL:0<L)
    (hMbig:36*(1+(8/3:ℝ)*B*μ.real (closedBall (0:E) 1))≤M)
    (hs:∀i,0<s i)(hEll:∀i,L≤ell i)
    (hsep:∀i k,i≠k→s i≤dist (y i) (y k))
    (hSmall:∀i,(M+1)*ell i≤s i/100)(hSmallExt:∀i,M*ell i+M*L≤s i/100)
    (hAssigned:∀j i,home j=some i→dist (z j) (y i)≤ell i)
    (hOut:∀j,home j=none→∀i,L/2≤dist (y i) (z j))
    (hDistinct:∀a b:I⊕J,a≠b→londonDefectLocation y z a≠londonDefectLocation y z b)
    (hIonic:∀i,londonIonicElectronCount home i≠1):
    let x:=londonDefectLocation y z
    let R:=londonDefectRadius home (fun i=>M*ell i) (M*L)
    let C:=1+(8/3:ℝ)*B*μ.real (closedBall (0:E) 1)
    londonCoulombEnergy μ (londonSignedDensity ζ londonDefectWeight x R Finset.univ)≤
      londonDefectCross home (fun a b=>londonCoulombKernel (x a) (x b))+
      (∑i:I,londonIonicReservedRepulsion z home i)+
      C/(M*L)*(∑i:I,|(londonIonicElectronCount home i:ℝ)-1|)+
      (C/(M*L)+2/L)*(Fintype.card {j:J//home j=none}:ℝ):=by
  obtain ⟨hN,hE⟩:=actual_london_radial_smear_newton μ hDim ζ grad hζ hGrad hDeriv hζint hGradI hMass hPos hB hC hBound hGBound hSupp hGSupp hRad
  have hCap(x:E):ζ x≤B:=by simpa [Real.norm_of_nonneg (hPos x)] using hBound x
  exact actual_london_physical_smear_reserved_main μ hDim ζ hζ hζint hMass hPos hB hCap hSupp hN hE y z home s ell hM hL
    hMbig hs hEll hsep hSmall hSmallExt hAssigned hOut hDistinct hIonic

#print axioms actual_london_radial_smear_newton
#print axioms actual_london_radial_smear_reserved_main
end
end LondonLower
