import LondonActualMovingPointDefectPaidReadouts
import LondonActualComplexNeutralSpectator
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

/-- Genuine complex neutral-block field and point-charge payment.
Both real and imaginary spatial components retain the same true
local gap and fixed source geometry; exact complex derivative and
weighted norm-square readouts avoid any assumed factorization. -/
theorem actual_london_complex_moving_point_defect_paid (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis K ℝ E)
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
    (F:((S⊕T)→E)→ℂ)(hF:ContDiff ℝ 1 F)(hFS:HasCompactSupport F)
    (R:S→ℝ)(hR:∀i,R i<ell i)(hLoc:∀q i,R i≤‖q (Sum.inl i)‖→F q=0)
    (hGeom:∀v:T→E,(∀x:S→E,F ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,v))=0)∨
      (∀i j,j∉external∨z j v∉ball (y i) (M*ell i+ell i+M*L)→
        r j +M*ell i+ell i≤dist (y i) (z j v)))
    (hOut:∀v:T→E,(∀x:S→E,F ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,v))=0)∨
      (∀i j,j∈external→L/2≤dist (y i) (z j v)))
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3):
    let ν:=londonManyMeasure μ (S⊕T)
    let sp:=londonNeutralSpectatorSplit (E:=E) S T
    let mass:=∫q:(S⊕T)→E,‖F q‖^2 ∂ν
    let e:=fun i=>londonNeutralDirichletInf μ (U i) (ell i)
    let H0:=londonComplexAssignedNeutralShiftedForm μ b U e F
    let ρ:=fun v:T→E=>londonSignedDensity p.ζ w (fun j=>z j v) r Finset.univ
    let D:=fun v:T→E=>londonCoulombEnergy μ (ρ v)
    let DE:=∫q:(S⊕T)→E,D (sp q).2*‖F q‖^2 ∂ν
    let V:=fun i j q=>w j*(londonCoulombKernel (y i) (z j (sp q).2)-
      londonCoulombKernel (y i+q (Sum.inl i)) (z j (sp q).2))
    (Integrable (fun q=>D (sp q).2*‖F q‖^2) ν) ∧
    (∀i:S,∀j:J,Integrable (fun q=>V i j q*‖F q‖^2) ν) ∧
    0≤H0 ∧ 0≤DE ∧
    -θ*H0+DE/2≤(∑i:S,∑j:J,∫q:(S⊕T)→E,V i j q*‖F q‖^2 ∂ν)+DE+
        ((2*AExt+2/L)*(external.card:ℝ))*mass:=by
  intro ν sp mass e H0 ρ D DE V
  let f:=fun q=>(F q).re
  let g:=fun q=>(F q).im
  have hf:ContDiff ℝ 1 f:=Complex.reCLM.contDiff.comp hF
  have hg:ContDiff ℝ 1 g:=Complex.imCLM.contDiff.comp hF
  have hfS:HasCompactSupport f:=hFS.comp_left (g:=Complex.re) (by simp)
  have hgS:HasCompactSupport g:=hFS.comp_left (g:=Complex.im) (by simp)
  have hfR(q:(S⊕T)→E)(i:S)(h:R i≤‖q (Sum.inl i)‖):f q=0:=by simp [f,hLoc q i h]
  have hgR(q:(S⊕T)→E)(i:S)(h:R i≤‖q (Sum.inl i)‖):g q=0:=by simp [g,hLoc q i h]
  have hfGeom(v:T→E):(∀x:S→E,londonNeutralSpectatorSlice f v x=0)∨
      (∀i j,j∉external∨z j v∉ball (y i) (M*ell i+ell i+M*L)→
        r j +M*ell i+ell i≤dist (y i) (z j v)):=by
    rcases hGeom v with hh|hh
    · exact Or.inl (fun x=>by simp [londonNeutralSpectatorSlice,f,hh x])
    · exact Or.inr hh
  have hgGeom(v:T→E):(∀x:S→E,londonNeutralSpectatorSlice g v x=0)∨
      (∀i j,j∉external∨z j v∉ball (y i) (M*ell i+ell i+M*L)→
        r j +M*ell i+ell i≤dist (y i) (z j v)):=by
    rcases hGeom v with hh|hh
    · exact Or.inl (fun x=>by simp [londonNeutralSpectatorSlice,g,hh x])
    · exact Or.inr hh
  have hfOut(v:T→E):(∀x:S→E,londonNeutralSpectatorSlice f v x=0)∨(∀i j,j∈external→L/2≤dist (y i) (z j v)):=by
    rcases hOut v with hh|hh
    · exact Or.inl (fun x=>by simp [londonNeutralSpectatorSlice,f,hh x])
    · exact Or.inr hh
  have hgOut(v:T→E):(∀x:S→E,londonNeutralSpectatorSlice g v x=0)∨(∀i j,j∈external→L/2≤dist (y i) (z j v)):=by
    rcases hOut v with hh|hh
    · exact Or.inl (fun x=>by simp [londonNeutralSpectatorSlice,g,hh x])
    · exact Or.inr hh
  have HF:=actual_london_moving_point_defect_paid_readouts μ hDim b p external z hz hSource r w hr y s ell hs hsep
    hL hM hAExt hγ hθ hPay hGapPay hExt hEll hsmall hExtBound U d hU hd hUB u hu hMu hE hGap hRot f hf hfS R hR hfR hfGeom hfOut hVolume
  have HG:=actual_london_moving_point_defect_paid_readouts μ hDim b p external z hz hSource r w hr y s ell hs hsep
    hL hM hAExt hγ hθ hPay hGapPay hExt hEll hsmall hExtBound U d hU hd hUB u hu hMu hE hGap hRot g hg hgS R hR hgR hgGeom hgOut hVolume
  have hPos(i j:S)(h:i≠j):0<dist (y i) (y j):=(hs i).trans_le (hsep i j h)
  have hSmall(i j:S)(h:i≠j):ell i≤dist (y i) (y j)/10:=by
    linarith only [hsmall i,mul_pos hM (hL.trans_le (hEll i)),mul_pos hM hL,hsep i j h,hPos i j h]
  obtain ⟨hMass,hFree,_⟩:=actual_london_complex_neutral_readout μ hDim b y ell U e d hU hd hUB hPos hSmall F hF hFS R hR hLoc
  have hSplit(W:((S⊕T)→E)→ℝ)(h1:Integrable (fun q=>W q*(f q)^2) ν)(h2:Integrable (fun q=>W q*(g q)^2) ν):
      Integrable (fun q=>W q*‖F q‖^2) ν ∧
      (∫q:(S⊕T)→E,W q*‖F q‖^2 ∂ν)=(∫q:(S⊕T)→E,W q*(f q)^2 ∂ν)+(∫q:(S⊕T)→E,W q*(g q)^2 ∂ν):=by
    simp_rw [london_complex_norm_sq_real_imag,mul_add]
    exact ⟨h1.add h2,integral_add h1 h2⟩
  have hD:=hSplit (fun q=>D (sp q).2) HF.1 HG.1
  have hV(i:S)(j:J):=hSplit (V i j) (HF.2.1 i j) (HG.2.1 i j)
  have hF0:0≤londonAssignedNeutralShiftedForm μ b U e f:=HF.2.2.1
  have hG0:0≤londonAssignedNeutralShiftedForm μ b U e g:=HG.2.2.1
  have hD0f:0≤∫q:(S⊕T)→E,D (sp q).2*(f q)^2 ∂ν:=HF.2.2.2.1
  have hD0g:0≤∫q:(S⊕T)→E,D (sp q).2*(g q)^2 ∂ν:=HG.2.2.2.1
  refine ⟨hD.1,fun i j=>(hV i j).1,?_,?_,?_⟩
  · unfold H0;rw [hFree];exact add_nonneg hF0 hG0
  · unfold DE;rw [hD.2];exact add_nonneg hD0f hD0g
  · unfold H0 DE mass
    rw [hFree,hD.2,hMass]
    have hVRead(i:S)(j:J):(∫q:(S⊕T)→E,V i j q*‖F q‖^2 ∂ν)=
      (∫q:(S⊕T)→E,V i j q*(f q)^2 ∂ν)+(∫q:(S⊕T)→E,V i j q*(g q)^2 ∂ν):=(hV i j).2
    simp_rw [hVRead,Finset.sum_add_distrib]
    have H1:=HF.2.2.2.2
    have H2:=HG.2.2.2.2
    change -θ*londonAssignedNeutralShiftedForm μ b U e f+(∫q:(S⊕T)→E,D (sp q).2*(f q)^2 ∂ν)/2≤
      (∑i:S,∑j:J,∫q:(S⊕T)→E,V i j q*(f q)^2 ∂ν)+(∫q:(S⊕T)→E,D (sp q).2*(f q)^2 ∂ν)+
      ((2*AExt+2/L)*(external.card:ℝ))*(∫q:(S⊕T)→E,(f q)^2 ∂ν) at H1
    change -θ*londonAssignedNeutralShiftedForm μ b U e g+(∫q:(S⊕T)→E,D (sp q).2*(g q)^2 ∂ν)/2≤
      (∑i:S,∑j:J,∫q:(S⊕T)→E,V i j q*(g q)^2 ∂ν)+(∫q:(S⊕T)→E,D (sp q).2*(g q)^2 ∂ν)+
      ((2*AExt+2/L)*(external.card:ℝ))*(∫q:(S⊕T)→E,(g q)^2 ∂ν) at H2
    linarith only [H1,H2]
#print axioms actual_london_complex_moving_point_defect_paid
end
end LondonLower
