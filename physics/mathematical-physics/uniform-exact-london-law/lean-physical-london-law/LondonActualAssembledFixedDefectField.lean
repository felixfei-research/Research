import LondonActualNeutralGreenNewtonMain
import LondonActualNeutralFixedDefectField
import LondonActualDirichletRemoteDefectZero
import LondonActualCompactGreenCutoff
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J S N:Type*}[Fintype J][DecidableEq J][Fintype S][DecidableEq S][Fintype N][DecidableEq N]
variable {K:Type*}[Fintype K]

/-- True smooth signed physical defect charges, with kernel-verified
Green field and Newton cancellation for the actual local Dirichlet
ground state. The entangled neutral product-wave estimate requires no
supplied field gradient, Coulomb identity, or scalar compression
hypothesis. The geometric remote-source separation is explicit. -/
theorem actual_london_assembled_fixed_defect_field
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis K ℝ E)
    (p:LondonRadialNormalizedBlob μ)
    (external:Finset J)(z:J→E)(r:J→ℝ)(w:J→ℝ)(hr:∀j,0<r j)
    (y:S→E)(s ell:S→ℝ)(hs:∀i,0<s i)
    (hsep:∀i j,i≠j→s i≤dist (y i) (y j))
    {L M β AExt:ℝ}(hL:0<L)(hM:0<M)(hβ:0<β)(hAExt:0≤AExt)
    (hEll:∀i,L≤ell i)(hsmall:∀i,M*ell i+ell i+M*L≤s i/100)
    (hExtBound:∀j∈external,|w j| *(r j)⁻¹*(1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1))≤AExt)
    (hRemoteSep:∀i j,j∉external∨z j∉ball (y i) (M*ell i+ell i+M*L) → r j +M*ell i+ell i≤dist (y i) (z j))
    (u:S→LondonAtomicH1Graph μ)(hu:∀i,u i∈londonAtomicDirichlet μ (ell i))(hMu:∀i,‖(u i).1‖=1)
    (hRot:∀i(A:E≃ₗᵢ[ℝ] E),londonAtomicRotateGraph μ A (u i)=u i)
    (idx:S→N)(ψ:(N→E)→ℝ)(hψM:Measurable ψ)(hψ:MemLp ψ 2 (Measure.pi (fun _:N=>μ)))
    (hψS:∀q i,ell i≤‖q (idx i)‖→ψ q=0)
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3):
    let ν:=Measure.pi (fun _:N=>μ)
    let mass:=∫q:N→E,(ψ q)^2 ∂ν
    let P:=fun i=>londonCoordinateGroundProj μ ((u i).1:E→ℝ) ψ (idx i)
    let ρ:=londonSignedDensity p.ζ w z r Finset.univ
    let Φ:=londonChargePotential μ ρ
    let D:=londonCoulombEnergy μ ρ
    let W:=fun i=>londonPhysicalDefectPotential μ p.ζ Φ (M*ell i) (y i)
    0≤D ∧ (∀i:S,Integrable (fun q:N→E=>W i (q (idx i))*(ψ q)^2) ν) ∧
    -β*(∑i:S,(mass-(∫q:N→E,(P i q)^2 ∂ν)))-
      (2*AExt*(external.card:ℝ)+9/(4*β)*(8*Real.pi*(∫x,(p.ζ x)^2 ∂μ)/(M^3*L))*D)*mass≤
    ∑i:S,∫q:N→E,W i (q (idx i))*(ψ q)^2 ∂ν:=by
  let ρ:=londonSignedDensity p.ζ w z r Finset.univ
  let F:=londonShiftedCoulomb μ (londonSignedGradient p.g w z r Finset.univ)
  let Φ:=londonChargePotential μ ρ
  let Φj:=fun j x=>w j*londonSmearPotential μ p.ζ (z j) (r j) x
  let A:=fun j=>|w j| *(r j)⁻¹*(1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1))
  let D:=londonCoulombEnergy μ ρ
  have hcap(x:E):p.ζ x≤p.B:=by simpa [Real.norm_of_nonneg (p.positive x)] using p.bound x
  have hζsq:Integrable (fun x=>(p.ζ x)^2) μ:=by
    apply (p.integrableζ.norm.mul_const p.B).mono' (p.continuousζ.pow 2).aestronglyMeasurable
    exact Eventually.of_forall (fun x=>by
      rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (p.positive x)]
      simpa [pow_two] using mul_le_mul_of_nonneg_left (hcap x) (p.positive x))
  have hSum:Φ=fun x=>∑j,Φj j x:=by
    funext x
    exact actual_london_signed_potential_source_sum μ hDim p.ζ p.continuousζ p.integrableζ p.mass p.positive p.Bnonnegative hcap w z r hr Finset.univ x
  have hPat:=actual_london_signed_potential_field μ hDim p.ζ p.g p.continuousζ p.continuousg p.derivative p.integrableζ p.integrableg p.Bnonnegative p.Cnonnegative p.bound p.gradbound p.supportζ p.supportg w z r hr Finset.univ
  obtain ⟨hΦC,hFC,hPD,hPB,hFB⟩:=hPat
  obtain ⟨B,hB⟩:∃B:ℝ,∀x,‖Φ x‖≤B:=⟨_,hPB⟩
  obtain ⟨C,hC⟩:∃C:ℝ,∀x,‖F x‖≤C:=⟨_,hFB⟩
  have hB0:0≤B:=(norm_nonneg _).trans (hB 0)
  have hC0:0≤C:=(norm_nonneg _).trans (hC 0)
  have hPhiC(j:J):Continuous (Φj j):=by
    have H: londonChargePotential μ (londonSignedDensity p.ζ w z r {j})=Φj j:=by
      funext x
      simpa [Φj] using actual_london_signed_potential_source_sum μ hDim p.ζ p.continuousζ p.integrableζ p.mass p.positive p.Bnonnegative hcap w z r hr {j} x
    rw [←H]
    exact (actual_london_signed_potential_field μ hDim p.ζ p.g p.continuousζ p.continuousg p.derivative p.integrableζ p.integrableg
      p.Bnonnegative p.Cnonnegative p.bound p.gradbound p.supportζ p.supportg w z r hr {j}).1
  have hA(j:J):0≤A j:=by
    unfold A
    have :=p.Bnonnegative
    have :=hr j
    positivity
  have hBound(j:J)(x:E):|Φj j x|≤A j:=by
    have H:=actual_london_smear_potential_bound μ hDim p.ζ p.continuousζ.measurable p.integrableζ p.mass p.positive p.Bnonnegative hcap x (z j) (hr j)
    unfold Φj A
    rw [abs_mul,abs_of_nonneg H.2.1, mul_assoc]
    exact mul_le_mul_of_nonneg_left H.2.2 (abs_nonneg _)
  obtain ⟨χ,gχ,G,hχ,hgc,hDχ,h0,h1,hInner,hOuter,hgIn,hgOut,hG,hGB⟩:=actual_london_compact_green_cutoff μ
  have hGreen:=actual_london_signed_green_physical μ hDim p.ζ p.g p.continuousζ p.continuousg p.derivative
    p.integrableζ p.integrableg p.mass p.positive p.Bnonnegative p.Cnonnegative p.bound p.gradbound p.supportζ p.supportg
    w z r hr Finset.univ χ gχ hχ hgc hDχ h0 h1 hInner hOuter hgIn hgOut hG hGB hVolume
  have hNewton:∀(x y:E)(r:ℝ),0 < r → r ≤ dist x y→londonSmearPotential μ p.ζ y r x=londonCoulombKernel x y:=
    (actual_london_radial_smear_newton μ hDim p.ζ p.g p.continuousζ p.continuousg p.derivative
      p.integrableζ p.integrableg p.mass p.positive p.Bnonnegative p.Cnonnegative p.bound p.gradbound p.supportζ p.supportg p.radial).2
  have hRemote(i:S)(j:J)(hj:j∉external∨z j∉ball (y i) (M*ell i+ell i+M*L)):
      londonCellGroundScalar μ p.ζ (Φj j) (M*ell i) (ell i) (y i) ((u i).1:E→ℝ)=0:=by
    have hE:=hL.trans_le (hEll i)
    exact actual_london_dirichlet_remote_defect_zero μ hDim p.ζ p.supportζ hNewton
      (y i) (z j) (hr j) (mul_pos hM hE) hE (hRemoteSep i j hj) (w j) (u i) (hu i) (hMu i) (hRot i)
  have hD0:0≤D:=by
    have H:0≤∫x:E,‖F x‖^2 ∂μ:=integral_nonneg (fun x=>sq_nonneg _)
    rw [hGreen.2.1] at H
    exact nonneg_of_mul_nonneg_right H (by positivity:0<8*Real.pi)
  have h:=actual_london_neutral_fixed_defect_field μ hDim b p.ζ Φj F p.continuousζ p.integrableζ hζsq p.supportζ p.mass p.positive
    hPhiC A hA hBound hFC hGreen.1 (by rw [←hSum];exact hPD)
    hB0 hC0 (by intro x;have HH:=hB x;rw [hSum] at HH;exact HH) hC external z y s ell hs hsep hL hM hβ hAExt hEll hsmall
    hExtBound hGreen.2.1 u hu hMu hRemote idx ψ hψM hψ hψS
  dsimp only
  change 0≤D ∧ _ 
  refine ⟨hD0,?_⟩
  simpa only [←hSum] using h
#print axioms actual_london_assembled_fixed_defect_field
end
end LondonLower
