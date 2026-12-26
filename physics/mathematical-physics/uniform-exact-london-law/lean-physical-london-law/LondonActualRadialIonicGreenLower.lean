import LondonActualRadialNewtonPhysical

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I] {J:Type*} [Fintype J] [DecidableEq J]

/-- Actual single electrostatic energy for all ionic and exterior
sources: the same physical field pays the lower defect comparison,
with both Newton hypotheses and signed Coulomb positivity supplied
by kernel-checked physical proofs. The compact C¹ test cutoff is
still an explicit structural hypothesis. -/
theorem actual_london_radial_ionic_green_lower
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
    (hIonic:∀i,londonIonicElectronCount home i≠1)
    (χ:E→ℝ)(gχ:E→E)(hχ:Continuous χ)(hgc:Continuous gχ)
    (hDχ:∀x,HasFDerivAt χ (innerSL ℝ (gχ x)) x)
    (h0:∀x,0≤χ x)(h1:∀x,χ x≤1)(hInner:∀x,‖x‖≤1→χ x=1)
    (hOuter:∀x,2≤‖x‖→χ x=0)
    (hgIn:∀x,‖x‖≤1→gχ x=0)(hgOut:∀x,2≤‖x‖→gχ x=0)
    {G:ℝ}(hG:0≤G)(hg:∀x,‖gχ x‖≤G)
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3):
    let x:=londonDefectLocation y z
    let R:=londonDefectRadius home (fun i=>M*ell i) (M*L)
    let C:=1+(8/3:ℝ)*B*μ.real (closedBall (0:E) 1)
    let ρ:=londonSignedDensity ζ londonDefectWeight x R Finset.univ
    let F:=londonShiftedCoulomb μ (londonSignedGradient grad londonDefectWeight x R Finset.univ)
    let D:=londonCoulombEnergy μ ρ
    MemLp F 2 μ ∧
      (∫u,‖F u‖^2 ∂μ)=8*Real.pi*D ∧
      0≤D ∧ D≤
      londonDefectCross home (fun a b=>londonCoulombKernel (x a) (x b))+
      (∑i:I,londonIonicReservedRepulsion z home i)+
      C/(M*L)*(∑i:I,|(londonIonicElectronCount home i:ℝ)-1|)+
      (C/(M*L)+2/L)*(Fintype.card {j:J//home j=none}:ℝ) :=by
  let x:=londonDefectLocation y z
  let R:=londonDefectRadius home (fun i=>M*ell i) (M*L)
  have hR(a:I⊕J):0<R a:=by
    cases a with
    | inl i => exact mul_pos hM (hL.trans_le (hEll i))
    | inr j =>
      unfold R londonDefectRadius
      cases h:home j with
      | none => simpa [h] using mul_pos hM hL
      | some i => simpa [h] using mul_pos hM (hL.trans_le (hEll i))
  have H:=actual_london_signed_green_physical μ hDim ζ grad hζ hGrad hDeriv hζint hGradI hMass hPos hB hC hBound hGBound
    hSupp hGSupp londonDefectWeight x R hR Finset.univ χ gχ hχ hgc hDχ h0 h1 hInner hOuter hgIn hgOut hG hg hVolume
  obtain ⟨hF,hEnergy,hD⟩:=H
  exact ⟨hF,hEnergy,hD,actual_london_radial_smear_reserved_main μ hDim ζ grad hζ hGrad hDeriv hζint hGradI hMass hPos hB hC hBound hGBound hSupp hGSupp hRad
    y z home s ell hM hL hMbig hs hEll hsep hSmall hSmallExt hAssigned hOut hDistinct hIonic⟩

#print axioms actual_london_radial_ionic_green_lower
end
end LondonLower
