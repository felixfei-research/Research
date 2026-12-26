import LondonActualNeutralDefectMain

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Metric Set Filter
open scoped BigOperators InnerProductSpace Topology
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J S K:Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S] [Fintype K]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem actual_london_adaptive_defect_coefficient {L M I:ℝ}(hL:0<L)(hM:0<M)(hI:0≤I):
    9/(4*(Real.sqrt L)⁻¹)*(8*Real.pi*I/(M^3*L))=
      18*Real.pi*I/(M^3*Real.sqrt L) := by
  have hS:0<Real.sqrt L:=Real.sqrt_pos.2 hL
  have hQ:Real.sqrt L^2=L:=Real.sq_sqrt hL.le
  field_simp [hS.ne',hM.ne',hL.ne']
  rw [hQ]
  ring

/-- Final actual variable-radius neutral defect absorption. The same
positive Coulomb energy and the actual exterior penalty jointly pay
all neutral source and mixed-excited coupling errors; the only remaining
loss is small relative to actual neutral gap energy. The ordinary
per-source harmonic averaging and Coulomb smooth realization remain
named physical inputs. -/
theorem actual_london_neutral_defect_absorption
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis K ℝ E)
    (ζ:E→ℝ)(Φ:J→E→ℝ)(grad:E→E)
    (hζ:Continuous ζ)(hζint:Integrable ζ μ)(hζsq:Integrable (fun x=>(ζ x)^2) μ)
    (hSupp:∀z,1≤‖z‖→ζ z=0)(hMassζ:(∫x,ζ x ∂μ)=1)(hPos:∀x,0≤ζ x)
    (hΦ:∀j,Continuous (Φ j))(A:J→ℝ)(hA:∀j,0≤A j)(hBound:∀j x,|Φ j x|≤A j)
    (hgrad:Continuous grad)(hGradL2:MemLp grad 2 μ)
    (hDeriv:∀x,HasFDerivAt (fun u=>∑j,Φ j u) (innerSL ℝ (grad x)) x)
    {B C:ℝ}(hB:0≤B)(hC:0≤C)(hTotalBound:∀x,‖∑j,Φ j x‖≤B)(hGBound:∀x,‖grad x‖≤C)
    (external:Finset J)(z:J→E)(y:S→E)(s ell:S→ℝ)(hs:∀i,0<s i)
    (hsep:∀i j,i≠j→s i≤dist (y i) (y j))
    {L M D AExt mass penalty gap H0:ℝ}
    (hL:0<L)(hM:0<M)(hGap:0<gap)(hAExt:0≤AExt)(hmass:0≤mass)
    (hEll:∀i,L≤ell i)(hsmall:∀i,M*ell i+ell i+M*L≤s i/100)
    (hExtBound:∀j∈external,A j≤AExt)(hExteriorPay:2*AExt≤penalty)
    (hFieldPay:18*Real.pi*(∫x,(ζ x)^2 ∂μ)≤(1/2:ℝ)*M^3*Real.sqrt L)
    (hCoulomb:(∫x,‖grad x‖^2 ∂μ)=8*Real.pi*D)
    (g:S→E→ℝ)(ψ:S→E→H)
    (hg:∀i,MemLp (g i) 2 (μ.restrict (ball (0:E) (ell i))))
    (hNorm:∀i,(∫x in ball (0:E) (ell i),(g i x)^2 ∂μ)=1)
    (hψ:∀i,MemLp (ψ i) 2 (μ.restrict (ball (0:E) (ell i))))
    (hMassψ:∀i,londonMass (μ.restrict (ball (0:E) (ell i))) (ψ i)=mass)
    (hRemote:∀i j,j∉external∨z j∉ball (y i) (M*ell i+ell i+M*L)→
      londonCellGroundScalar μ ζ (Φ j) (M*ell i) (ell i) (y i) (g i)=0)
    (hGapEnergy:gap*(∑i,(londonCellExcitedMass μ (ell i) (g i) (ψ i))^2)≤H0):
    -(Real.sqrt L)⁻¹/gap*H0+(D/2)*mass^2≤
      (∑i,londonCellNeutralPotentialEnergy μ ζ (fun u=>∑j,Φ j u) (M*ell i) (ell i) (y i) (ψ i))+
        (D+penalty*(external.card:ℝ))*mass^2 := by
  let I:=∫x,(ζ x)^2 ∂μ
  have hI:0≤I:=integral_nonneg (fun x=>sq_nonneg _)
  let β:ℝ:=(Real.sqrt L)⁻¹
  have hS:0<Real.sqrt L:=Real.sqrt_pos.2 hL
  have hβ:0<β:=inv_pos.mpr hS
  have H:=actual_london_neutral_defect_relative μ hDim b ζ Φ grad hζ hζint hζsq hSupp hMassζ hPos
    hΦ A hA hBound hgrad hGradL2 hDeriv hB hC hTotalBound hGBound external z y s ell hs hsep
    hL hM hβ hAExt hmass hEll hsmall hExtBound hCoulomb g ψ hg hNorm hψ hMassψ hRemote
  have hEq:9/(4*β)*(8*Real.pi*I/(M^3*L))=18*Real.pi*I/(M^3*Real.sqrt L):=
    actual_london_adaptive_defect_coefficient hL hM hI
  change -(β*_) - (2*AExt*(external.card:ℝ)+9/(4*β)*(8*Real.pi*I/(M^3*L))*D)*mass^2≤_ at H
  rw [hEq] at H
  have hD0:0≤D:=by
    have H':0≤∫x,‖grad x‖^2 ∂μ:=integral_nonneg (fun x=>sq_nonneg _)
    rw [hCoulomb] at H'
    exact nonneg_of_mul_nonneg_right H' (by positivity:0<8*Real.pi)
  have hPay:18*Real.pi*I/(M^3*Real.sqrt L)≤1/2:=
    (div_le_iff₀ (mul_pos (pow_pos hM _) hS)).2 (by change 18*Real.pi*I≤_;nlinarith only [hFieldPay])
  have HP:=mul_le_mul_of_nonneg_right hPay hD0
  have HE:=mul_le_mul_of_nonneg_right hExteriorPay (Nat.cast_nonneg external.card : (0:ℝ)≤(external.card:ℝ))
  have H2:=mul_le_mul_of_nonneg_right (add_le_add HE HP) (sq_nonneg mass)
  have HG:=mul_le_mul_of_nonneg_left hGapEnergy (show 0≤β/gap by positivity)
  have HG':β*(∑i,(londonCellExcitedMass μ (ell i) (g i) (ψ i))^2)≤β/gap*H0:=by
    have EE:(β/gap)*(gap*(∑i,(londonCellExcitedMass μ (ell i) (g i) (ψ i))^2))=
      β*(∑i,(londonCellExcitedMass μ (ell i) (g i) (ψ i))^2):=by field_simp [hGap.ne']
    rwa [EE] at HG
  change -β/gap*H0+D/2*mass^2≤_
  ring_nf at H H2 HG' ⊢
  linarith only [H,H2,HG']

#print axioms actual_london_adaptive_defect_coefficient
#print axioms actual_london_neutral_defect_absorption
end
end LondonLower
