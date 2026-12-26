import LondonActualMovingPointDefectPaid
import LondonActualIntegratedPointNeutralDefect
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J S T:Type*}[Fintype J][DecidableEq J][Fintype S][DecidableEq S][Fintype T][DecidableEq T]
variable {K:Type*}[Fintype K][DecidableEq K]

/-- The complete real point-defect payment interface also returns
absolute integrability of every literal energy term required for the
complex norm-square readout, directly from the earlier verified
moving-field and point comparison proofs. -/
theorem actual_london_moving_point_defect_paid_readouts (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis K ℝ E)
    (p:LondonRadialNormalizedBlob μ)(external:Finset J)
    (z:J→(T→E)→E)(hz:∀j,Measurable (z j))
    (hSource:∀j,(∃v:E,z j=fun _=>v)∨(∃k:T,∃a:E,z j=fun v=>a+v k))
    (r w:J→ℝ)(hr:∀j,0<r j)
    (y:S→E)(s ell:S→ℝ)(hs:∀i,0<s i)
    (hsep:∀i j,i≠j→s i≤dist (y i) (y j))
    {L M AExt γ θ:ℝ}(hL:0<L)(hM:0<M)(hAExt:0≤AExt)(hγ:0<γ)(hθ:0≤θ)
    (hPay:18*Real.pi*(∫x,(p.ζ x)^2 ∂μ)≤(1/2:ℝ)*M^3*Real.sqrt L)
    (hGapPay:(Real.sqrt L)⁻¹/γ≤θ)
    (hExt:∀j∈external,r j=M*L ∧ w j= -1)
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
    (hOut:∀v:T→E,(∀x:S→E,londonNeutralSpectatorSlice F v x=0)∨
      (∀i j,j∈external→L/2≤dist (y i) (z j v)))
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3):
    let ν:=londonManyMeasure μ (S⊕T)
    let sp:=londonNeutralSpectatorSplit (E:=E) S T
    let mass:=∫q:(S⊕T)→E,(F q)^2 ∂ν
    let e:=fun i=>londonNeutralDirichletInf μ (U i) (ell i)
    let H0:=londonAssignedNeutralShiftedForm μ b U e F
    let ρ:=fun v:T→E=>londonSignedDensity p.ζ w (fun j=>z j v) r Finset.univ
    let D:=fun v:T→E=>londonCoulombEnergy μ (ρ v)
    let DE:=∫q:(S⊕T)→E,D (sp q).2*(F q)^2 ∂ν
    let V:=fun i j q=>w j*(londonCoulombKernel (y i) (z j (sp q).2)-
      londonCoulombKernel (y i+q (Sum.inl i)) (z j (sp q).2))
    (Integrable (fun q:(S⊕T)→E=>D (sp q).2*(F q)^2) ν) ∧
    (∀i:S,∀j:J,Integrable (fun q:(S⊕T)→E=>V i j q*(F q)^2) ν) ∧
    0≤H0 ∧ 0≤DE ∧
    -θ*H0+DE/2≤(∑i:S,∑j:J,∫q:(S⊕T)→E,V i j q*(F q)^2 ∂ν)+DE+
        ((2*AExt+2/L)*(external.card:ℝ))*mass:=by
  intro ν sp mass e H0 ρ D DE V
  have H:=actual_london_moving_defect_field_paid μ hDim b p external z hz r w hr y s ell hs hsep
    hL hM hAExt hγ hθ hPay hGapPay hEll hsmall hExtBound U d hU hd hUB u hu hMu hE hGap hRot F hF hFS R hR hLoc hGeom hVolume
  have hRemote:∀v:T→E,(∀x:S→E,londonNeutralSpectatorSlice F v x=0)∨
      (∀i j,j∉external → r j+M*ell i+ell i≤dist (y i) (z j v)):=by
    intro v;rcases hGeom v with h|h
    · exact Or.inl h
    · exact Or.inr (fun i j hj=>h i j (Or.inl hj))
  have hSmall:∀i,M*ell i+M*L≤s i/100:=fun i=>by
    linarith only [hsmall i,hL.trans_le (hEll i)]
  have HP:=actual_london_integrated_point_neutral_defect μ hDim p external z hz hSource r w hr y s ell hL hM hs
    (fun i=>hL.trans_le (hEll i)) hsep hSmall hExt F hF.continuous hFS (fun q i h=>hLoc q i ((hR i).le.trans h)) hRemote hOut H.2.2.1
  have HF:=actual_london_moving_defect_fubini μ hDim b p external z hz r w hr y s ell hs hsep
    hL hM (inv_pos.mpr (Real.sqrt_pos.2 hL)) hAExt hEll hsmall hExtBound u hu hMu hRot F hF.continuous.measurable
    (hF.continuous.memLp_of_hasCompactSupport hFS) (fun q i h=>hLoc q i ((hR i).le.trans h)) hGeom hVolume
  refine ⟨HF.1,HP.2.1,H.1,H.2.1,?_⟩
  have H1:=H.2.2.2
  have H2:=HP.2.2
  linarith only [H1,H2]
#print axioms actual_london_moving_point_defect_paid_readouts
end
end LondonLower
