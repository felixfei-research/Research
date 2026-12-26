import LondonActualRemoteNewtonGround

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 4500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J S K:Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S] [Fintype K]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Compact, smooth, radial normalized probability density on the
actual three-dimensional coordinate space. Can be used for both
ionic smear and (scaled) ground probability density. -/
structure LondonRadialNormalizedBlob where
  ζ:E→ℝ
  g:E→E
  continuousζ:Continuous ζ
  continuousg:Continuous g
  derivative:∀v,HasFDerivAt ζ (innerSL ℝ (g v)) v
  integrableζ:Integrable ζ μ
  integrableg:Integrable g μ
  mass:(∫x,ζ x ∂μ)=1
  positive:∀x,0≤ζ x
  B:ℝ
  C:ℝ
  Bnonnegative:0≤B
  Cnonnegative:0≤C
  bound:∀v,‖ζ v‖≤B
  gradbound:∀v,‖g v‖≤C
  supportζ:∀v,1≤‖v‖→ζ v=0
  supportg:∀v,1≤‖v‖→g v=0
  radial:∀x y:E,‖x‖=‖y‖→ζ x=ζ y

/-- Neutral coupling to genuine finite smooth signed charges, for
arbitrary geometry, actual one-site radial ground probability
densities, and common quantum marginal mass. Removes both formerly
supplied hCoulomb and hRemote from R6, replacing them with their
actual kernel-checked Green and radial Newton proofs. -/
theorem actual_london_neutral_green_newton_relative
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis K ℝ E)
    (p:LondonRadialNormalizedBlob μ)(q:S→LondonRadialNormalizedBlob μ)
    (external:Finset J)(z:J→E)(r:J→ℝ)(w:J→ℝ)(hr:∀j,0<r j)
    (y:S→E)(s ell:S→ℝ)(hs:∀i,0<s i)
    (hsep:∀i j,i≠j→s i≤dist (y i) (y j))
    {L M β AExt mass:ℝ}(hL:0<L)(hM:0<M)(hβ:0<β)(hAExt:0≤AExt)(hmass:0≤mass)
    (hEll:∀i,L≤ell i)(hsmall:∀i,M*ell i+ell i+M*L≤s i/100)
    (hExtBound:∀j∈external,|w j| *(r j)⁻¹*(1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1))≤AExt)
    (hRemoteSep:∀i j,j∉external∨z j∉ball (y i) (M*ell i+ell i+M*L) → r j +M*ell i+ell i≤dist (y i) (z j))
    (g:S→E→ℝ)(ψ:S→E→H)
    (hg:∀i,MemLp (g i) 2 (μ.restrict (ball (0:E) (ell i))))
    (hNorm:∀i,(∫x in ball (0:E) (ell i),(g i x)^2 ∂μ)=1)
    (hGround:∀i x,x∈ball (0:E) (ell i)→(g i x)^2=londonBlob (q i).ζ 0 (ell i) x)
    (hψ:∀i,MemLp (ψ i) 2 (μ.restrict (ball (0:E) (ell i))))
    (hMassψ:∀i,londonMass (μ.restrict (ball (0:E) (ell i))) (ψ i)=mass)
    (χ:E→ℝ)(gχ:E→E)(hχ:Continuous χ)(hgc:Continuous gχ)
    (hDχ:∀x,HasFDerivAt χ (innerSL ℝ (gχ x)) x)
    (h0:∀x,0≤χ x)(h1:∀x,χ x≤1)(hInner:∀x,‖x‖≤1→χ x=1)
    (hOuter:∀x,2≤‖x‖→χ x=0)
    (hgIn:∀x,‖x‖≤1→gχ x=0)(hgOut:∀x,2≤‖x‖→gχ x=0)
    {G:ℝ}(hG:0≤G)(hGB:∀x,‖gχ x‖≤G)
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3):
    let ρ:=londonSignedDensity p.ζ w z r Finset.univ
    let Φ:=londonChargePotential μ ρ
    let D:=londonCoulombEnergy μ ρ;
    -(β*(∑i,(londonCellExcitedMass μ (ell i) (g i) (ψ i))^2))-
      (2*AExt*(external.card:ℝ)+9/(4*β)*(8*Real.pi*(∫x,(p.ζ x)^2 ∂μ)/(M^3*L))*D)*mass^2≤
    ∑i,londonCellNeutralPotentialEnergy μ p.ζ Φ (M*ell i) (ell i) (y i) (ψ i) := by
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
  have hGreen:=actual_london_signed_green_physical μ hDim p.ζ p.g p.continuousζ p.continuousg p.derivative
    p.integrableζ p.integrableg p.mass p.positive p.Bnonnegative p.Cnonnegative p.bound p.gradbound p.supportζ p.supportg
    w z r hr Finset.univ χ gχ hχ hgc hDχ h0 h1 hInner hOuter hgIn hgOut hG hGB hVolume
  have hNewton(p':LondonRadialNormalizedBlob μ):∀(x y:E)(r:ℝ),0 < r → r ≤ dist x y → londonSmearPotential μ p'.ζ y r x=londonCoulombKernel x y:=
    (actual_london_radial_smear_newton μ hDim p'.ζ p'.g p'.continuousζ p'.continuousg p'.derivative p'.integrableζ p'.integrableg
      p'.mass p'.positive p'.Bnonnegative p'.Cnonnegative p'.bound p'.gradbound p'.supportζ p'.supportg p'.radial).2
  have hRemote(i:S)(j:J)(hj:j∉external∨z j∉ball (y i) (M*ell i+ell i+M*L)):
      londonCellGroundScalar μ p.ζ (Φj j) (M*ell i) (ell i) (y i) (g i)=0:=by
    have hE:=hL.trans_le (hEll i)
    exact actual_london_remote_ground_zero μ hDim p.ζ (q i).ζ p.supportζ (q i).supportζ (hNewton p) (hNewton (q i))
      (q i).integrableζ (q i).mass (q i).positive (q i).Bnonnegative
        (fun x=>by simpa [Real.norm_of_nonneg ((q i).positive x)] using (q i).bound x) (q i).continuousζ
      (y i) (z j) (hr j) (mul_pos hM hE) hE (hRemoteSep i j hj) (w j) (g i) (hGround i)
  change _≤∑i,londonCellNeutralPotentialEnergy μ p.ζ Φ (M*ell i) (ell i) (y i) (ψ i)
  rw [hSum]
  exact actual_london_neutral_defect_relative μ hDim b p.ζ Φj F p.continuousζ p.integrableζ hζsq p.supportζ p.mass p.positive
    hPhiC A hA hBound hFC hGreen.1 (by rw [←hSum];exact hPD)
    hB0 hC0 (by intro x;have HH:=hB x;rw [hSum] at HH;exact HH) hC external z y s ell hs hsep hL hM hβ hAExt hmass hEll hsmall
    hExtBound hGreen.2.1 g ψ hg hNorm hψ hMassψ hRemote

#print axioms actual_london_neutral_green_newton_relative
end
end LondonLower
