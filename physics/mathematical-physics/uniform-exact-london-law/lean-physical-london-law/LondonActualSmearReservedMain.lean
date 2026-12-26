import LondonActualIonicReservedRepulsion

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I] {J:Type*} [Fintype J] [DecidableEq J]

/-- Actual electrostatic defect comparison, including the literal
half reserved ionic electron repulsion and all real exterior
losses. No supplied abstract self, cross, or reserve estimates. -/
theorem actual_london_physical_smear_reserved_main
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(hζ:Continuous ζ)
    (hζint:Integrable ζ μ)(hMass:(∫z,ζ z ∂μ)=1)(hPos:∀z,0≤ζ z)
    {B:ℝ}(hB:0≤B)(hCap:∀z,ζ z≤B)
    (hSupp:∀z,1≤‖z‖→ζ z=0)
    (hNewton:∀(x y:E)(r:ℝ),0 < r → x ≠ y → londonSmearPotential μ ζ y r x≤londonCoulombKernel x y)
    (hExterior:∀(x y:E)(r:ℝ),0 < r → r ≤ dist x y → londonSmearPotential μ ζ y r x=londonCoulombKernel x y)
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
  classical
  let x:=londonDefectLocation y z
  let R:=londonDefectRadius home (fun i=>M*ell i) (M*L)
  let C:=1+(8/3:ℝ)*B*μ.real (closedBall (0:E) 1)
  let D:=londonCoulombEnergy μ (londonSignedDensity ζ londonDefectWeight x R Finset.univ)
  let cross:=londonDefectCross home (fun a b=>londonCoulombKernel (x a) (x b))
  let n:=londonIonicElectronCount home
  let res:=londonIonicReservedRepulsion z home
  let nf:ℝ:=(Fintype.card {j:J//home j=none}:ℝ)
  let S:=∑c:I⊕J,londonCoulombEnergy μ (londonSignedDensity ζ londonDefectWeight x R (londonDefectGroup home c))
  change D≤cross+(∑i,res i)+C/(M*L)*(∑i,|(n i:ℝ)-1|)+(C/(M*L)+2/L)*nf
  have hC:0≤C:=by unfold C;positivity
  have hEp(i:I):0<ell i:=hL.trans_le (hEll i)
  have hU:0<M*L:=mul_pos hM hL
  have hCross:D-S-(2/L)*nf≤cross:=
    actual_london_physical_defect_cross_lower μ hDim ζ hζ hζint hMass hPos hB hCap hSupp
      hNewton hExterior y z home s ell hM hU hL hs hEp hsep hSmall hSmallExt hAssigned hOut hDistinct
  have hSelf:S≤(∑i,C*((n i:ℝ)+1)^2/(M*ell i))+C/(M*L)*nf:=
    actual_london_physical_defect_self_ledger μ hDim ζ hζ hζint hMass hPos hB hCap y z home
      (fun i=>M*ell i) (fun i=>mul_pos hM (hEp i)) hU
  have hNe(a b:J)(hne:a≠b):z a≠z b:=hDistinct (Sum.inr a) (Sum.inr b) (fun h=>hne (Sum.inr.inj h))
  have hPaid: (∑i,C*((n i:ℝ)+1)^2/(M*ell i))≤
      (∑i,res i)+C/(M*L)*(∑i,|(n i:ℝ)-1|):=by
    have H:=actual_all_ionic_self_paid n ell res hC hM hMbig hL hEll
      (fun i=>actual_london_ionic_reserved_nonnegative z home i)
      (fun i hi=>actual_london_ionic_reserved_lower y z home ell hAssigned hNe i hi)
    have hN(i:I):n i≠1:=hIonic i
    simpa only [ionicArtificialSelf,if_neg (hN _)] using H
  linarith only [hCross,hSelf,hPaid]

#print axioms actual_london_physical_smear_reserved_main
end
end LondonLower
