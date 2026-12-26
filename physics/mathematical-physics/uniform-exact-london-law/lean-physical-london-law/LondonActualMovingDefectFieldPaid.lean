import LondonActualMovingDefectFubini
import LondonActualNeutralSpectatorLower
import LondonActualUniformSpectatorExcitation
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J S T:Type*}[Fintype J][DecidableEq J][Fintype S][DecidableEq S][Fintype T][DecidableEq T]
variable {K:Type*}[Fintype K][DecidableEq K]

lemma actual_london_blob_charge_energy_nonnegative (hDim:Module.finrank ℝ E=3)
    (p:LondonRadialNormalizedBlob μ)(z:J→E)(r w:J→ℝ)(hr:∀j,0<r j)
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3):
    0≤londonCoulombEnergy μ (londonSignedDensity p.ζ w z r Finset.univ):=by
  obtain ⟨χ,gχ,G,hχ,hgc,hDχ,h0,h1,hInner,hOuter,hgIn,hgOut,hG,hGB⟩:=actual_london_compact_green_cutoff μ
  exact (actual_london_signed_green_physical μ hDim p.ζ p.g p.continuousζ p.continuousg p.derivative
    p.integrableζ p.integrableg p.mass p.positive p.Bnonnegative p.Cnonnegative p.bound p.gradbound p.supportζ p.supportg
    w z r hr Finset.univ χ gχ hχ hgc hDχ h0 h1 hInner hOuter hgIn hgOut hG hGB hVolume).2.2

/-- Actual field/neutral excitation absorption with physical spectator
dependence. The true local spectral gap is used coordinate by
coordinate, so the aggregate gap-energy hypothesis is proved for the
literal localized neutral shifted form. The Coulomb energy is itself
nonnegative, and at most half is spent on the field coupling. -/
theorem actual_london_moving_defect_field_paid (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis K ℝ E)
    (p:LondonRadialNormalizedBlob μ)(external:Finset J)
    (z:J→(T→E)→E)(hz:∀j,Measurable (z j))(r w:J→ℝ)(hr:∀j,0<r j)
    (y:S→E)(s ell:S→ℝ)(hs:∀i,0<s i)
    (hsep:∀i j,i≠j→s i≤dist (y i) (y j))
    {L M AExt γ θ:ℝ}(hL:0<L)(hM:0<M)(hAExt:0≤AExt)(hγ:0<γ)(hθ:0≤θ)
    (hPay:18*Real.pi*(∫x,(p.ζ x)^2 ∂μ)≤(1/2:ℝ)*M^3*Real.sqrt L)
    (hGapPay:(Real.sqrt L)⁻¹/γ≤θ)
    (hEll:∀i,L≤ell i)(hsmall:∀i,M*ell i+ell i+M*L≤s i/100)
    (hExtBound:∀j∈external,|w j| *(r j)⁻¹*(1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1))≤AExt)
    (U:S→E→ℝ)(d:S→ℝ)(hU:∀i,Measurable (U i))(hd:∀i,0≤d i)(hUB:∀i x,0≤U i x ∧ U i x≤d i)
    (u:S→LondonAtomicH1Graph μ)(hu:∀i,u i∈londonAtomicDirichlet μ (ell i))(hMu:∀i,‖(u i).1‖=1)
    (hE:∀i,londonNeutralShellEnergy μ (U i) (u i)=londonNeutralDirichletInf μ (U i) (ell i))
    (hGap:∀i v,v∈londonAtomicDirichlet μ (ell i)→⟪v.1,(u i).1⟫_ℝ=0→
      γ*‖v.1‖^2≤londonNeutralShellEnergy μ (U i) v-londonNeutralDirichletInf μ (U i) (ell i)*‖v.1‖^2)
    (hRot:∀i(A:E≃ₗᵢ[ℝ] E),londonAtomicRotateGraph μ A (u i)=u i)
    (F:((S⊕T)→E)→ℝ)(hF:ContDiff ℝ 1 F)(hFS:HasCompactSupport F)
    (R:S→ℝ)(hR:∀i,R i<ell i)(hLoc:∀q i,R i≤‖q (Sum.inl i)‖→F q=0)
    (hGeom:∀v:T→E,(∀x:S→E,londonNeutralSpectatorSlice F v x=0)∨
      (∀i j,j∉external∨z j v∉ball (y i) (M*ell i+ell i+M*L)→
        r j +M*ell i+ell i≤dist (y i) (z j v)))
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3):
    let ν:=londonManyMeasure μ (S⊕T)
    let sp:=londonNeutralSpectatorSplit (E:=E) S T
    let mass:=∫q:(S⊕T)→E,(F q)^2 ∂ν
    let e:=fun i=>londonNeutralDirichletInf μ (U i) (ell i)
    let H0:=londonAssignedNeutralShiftedForm μ b U e F
    let ρ:=fun v:T→E=>londonSignedDensity p.ζ w (fun j=>z j v) r Finset.univ
    let Φ:=fun v:T→E=>londonChargePotential μ (ρ v)
    let D:=fun v:T→E=>londonCoulombEnergy μ (ρ v)
    let W:=fun i v=>londonPhysicalDefectPotential μ p.ζ (Φ v) (M*ell i) (y i)
    let DE:=∫q:(S⊕T)→E,D (sp q).2*(F q)^2 ∂ν
    0≤H0 ∧ 0≤DE ∧
    (∀i:S,Integrable (fun q:(S⊕T)→E=>W i (sp q).2 (q (Sum.inl i))*(F q)^2) ν) ∧
    -θ*H0+DE/2≤(∑i:S,∫q:(S⊕T)→E,W i (sp q).2 (q (Sum.inl i))*(F q)^2 ∂ν)+DE+
        (2*AExt*(external.card:ℝ))*mass:=by
  intro ν sp mass e H0 ρ Φ D W DE
  let β:ℝ:=(Real.sqrt L)⁻¹
  have hβ:0<β:=inv_pos.mpr (Real.sqrt_pos.2 hL)
  have hFL:MemLp F 2 ν:=hF.continuous.memLp_of_hasCompactSupport hFS
  have hm:0≤mass:=integral_nonneg (fun x=>sq_nonneg _)
  let P:=fun i=>londonCoordinateGroundProj μ ((u i).1:E→ℝ) F (Sum.inl i)
  let Q:=∑i:S,(mass-(∫q:(S⊕T)→E,(P i q)^2 ∂ν))
  have hQ0:0≤Q:=by
    unfold Q
    apply Finset.sum_nonneg
    intro i _
    have hNorm:(∫x:E,((u i).1 x)^2 ∂μ)=1:=by
      simp_rw [pow_two];rw [london_l2_mass_pairing μ,real_inner_self_eq_norm_sq,hMu i,one_pow]
    have H:=actual_london_coordinate_ground_projection μ ((u i).1:E→ℝ)
      (Lp.stronglyMeasurable (u i).1).measurable (Lp.memLp (u i).1) hNorm F hF.continuous.measurable hFL (Sum.inl i)
    exact sub_nonneg.mpr H.2.2.2
  have hSite(i:S):γ*(mass-(∫q:(S⊕T)→E,(P i q)^2 ∂ν))≤
      (∫q:(S⊕T)→E,londonOneBodySiteDensity b F q (Sum.inl i) ∂ν)-
      (∫q:(S⊕T)→E,U i (q (Sum.inl i))*(F q)^2 ∂ν)-
      e i*mass:=actual_london_neutral_spectator_site_gap μ hDim b (U i) (hU i) (hd i) (hUB i) (ell i)
      (u i) (hu i) (hMu i) (hE i) γ (hGap i) F hF hFS (Sum.inl i) (hR i) (fun q h=>hLoc q i h)
  have hQ:γ*Q≤H0:=by
    have H:=Finset.sum_le_sum (s:=(Finset.univ:Finset S)) (fun i _=>hSite i)
    rw [←Finset.mul_sum] at H
    exact H
  have hH0:0≤H0:=(mul_nonneg hγ.le hQ0).trans hQ
  have H:=actual_london_moving_defect_fubini μ hDim b p external z hz r w hr y s ell hs hsep
    hL hM hβ hAExt hEll hsmall hExtBound u hu hMu hRot F hF.continuous.measurable hFL
    (fun q i h=>hLoc q i ((hR i).le.trans h)) hGeom hVolume
  have hDE:0≤DE:=integral_nonneg (fun q=>mul_nonneg
    (actual_london_blob_charge_energy_nonnegative μ hDim p (fun j=>z j (sp q).2) r w hr hVolume) (sq_nonneg _))
  have hA:=H.2.2
  let I:=∫x,(p.ζ x)^2 ∂μ
  have hI:0≤I:=integral_nonneg (fun x=>sq_nonneg _)
  have hEκ:9/(4*β)*(8*Real.pi*I/(M^3*L))=18*Real.pi*I/(M^3*Real.sqrt L):=
    actual_london_adaptive_defect_coefficient hL hM hI
  change -β*Q-(2*AExt*(external.card:ℝ))*mass-
    (9/(4*β)*(8*Real.pi*I/(M^3*L)))*DE≤_ at hA
  rw [hEκ] at hA
  have hPay':18*Real.pi*I/(M^3*Real.sqrt L)≤1/2:=
    (div_le_iff₀ (mul_pos (pow_pos hM _) (Real.sqrt_pos.2 hL))).2 (by simpa only [I,mul_assoc] using hPay)
  have hPaidField:=mul_le_mul_of_nonneg_right hPay' hDE
  have hPaidGap:β*Q≤θ*H0:=by
    have HH:=mul_le_mul_of_nonneg_left hQ (show 0≤β/γ by positivity)
    have HE:(β/γ)*(γ*Q)=β*Q:=by field_simp [hγ.ne']
    rw [HE] at HH
    exact HH.trans (mul_le_mul_of_nonneg_right hGapPay hH0)
  exact ⟨hH0,hDE,H.2.1,by linarith only [hA,hPaidField,hPaidGap]⟩
#print axioms actual_london_blob_charge_energy_nonnegative
#print axioms actual_london_moving_defect_field_paid
end
end LondonLower
