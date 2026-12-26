import LondonActualComplexMovingPointDefectPaid
import LondonActualSpinfulNeutralSpectatorC6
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

/-- Actual neutral--defect point Coulomb and field payment holds
componentwise and therefore for the complete finite spin sum, with
every complex entangled spectator wave supported by the same physical
assignment geometry, local ground states, and retained gap. -/
theorem actual_london_spinful_moving_point_defect_paid (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis K ℝ E)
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
    (Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)
    (hΨ:∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))
    (R:S→ℝ)(hR:∀i,R i<ell i)(hLoc:∀q i σ,R i≤‖q (Sum.inl i)‖→Ψ q σ=0)
    (hGeom:∀v:T→E,(∀(x:S→E)(σ:(S⊕T)→Fin 2),Ψ ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,v)) σ=0)∨
      (∀i j,j∉external∨z j v∉ball (y i) (M*ell i+ell i+M*L)→
        r j +M*ell i+ell i≤dist (y i) (z j v)))
    (hOut:∀v:T→E,(∀(x:S→E)(σ:(S⊕T)→Fin 2),Ψ ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,v)) σ=0)∨
      (∀i j,j∈external→L/2≤dist (y i) (z j v)))
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3):
    let ν:=londonManyMeasure μ (S⊕T)
    let sp:=londonNeutralSpectatorSplit (E:=E) S T
    let mass:=londonSpinfulMass μ Ψ
    let e:=fun i=>londonNeutralDirichletInf μ (U i) (ell i)
    let H0:=londonSpinfulAssignedNeutralShiftedForm μ b U e Ψ
    let ρ:=fun v:T→E=>londonSignedDensity p.ζ w (fun j=>z j v) r Finset.univ
    let D:=fun v:T→E=>londonCoulombEnergy μ (ρ v)
    let DE:=∑σ:(S⊕T)→Fin 2,∫q:(S⊕T)→E,D (sp q).2*‖Ψ q σ‖^2 ∂ν
    let V:=fun i j q=>w j*(londonCoulombKernel (y i) (z j (sp q).2)-
      londonCoulombKernel (y i+q (Sum.inl i)) (z j (sp q).2))
    (∀σ:(S⊕T)→Fin 2,Integrable (fun q=>D (sp q).2*‖Ψ q σ‖^2) ν ∧
      (∀i:S,∀j:J,Integrable (fun q=>V i j q*‖Ψ q σ‖^2) ν)) ∧
    0≤H0 ∧ 0≤DE ∧
    -θ*H0+DE/2≤(∑σ:(S⊕T)→Fin 2,∑i:S,∑j:J,∫q:(S⊕T)→E,V i j q*‖Ψ q σ‖^2 ∂ν)+DE+
        ((2*AExt+2/L)*(external.card:ℝ))*mass:=by
  intro ν sp mass e H0 ρ D DE V
  have H(σ:(S⊕T)→Fin 2):=actual_london_complex_moving_point_defect_paid μ hDim b p external z hz hSource r w hr y s ell hs hsep
    hL hM hAExt hγ hθ hPay hGapPay hExt hEll hsmall hExtBound U d hU hd hUB u hu hMu hE hGap hRot
    (fun q=>Ψ q σ) (hΨ σ) (hΨS σ) R hR (fun q i h=>hLoc q i σ h)
    (fun v=>(hGeom v).imp (fun H x=>H x σ) id) (fun v=>(hOut v).imp (fun H x=>H x σ) id) hVolume
  refine ⟨fun σ=>⟨(H σ).1,(H σ).2.1⟩,?_,?_,?_⟩
  · exact Finset.sum_nonneg (fun σ _=>(H σ).2.2.1)
  · exact Finset.sum_nonneg (fun σ _=>(H σ).2.2.2.1)
  · have hOne(σ:(S⊕T)→Fin 2):
      -θ*londonComplexAssignedNeutralShiftedForm μ b U e (fun q=>Ψ q σ)+
        (∫q:(S⊕T)→E,D (sp q).2*‖Ψ q σ‖^2 ∂ν)/2≤
      (∑i:S,∑j:J,∫q:(S⊕T)→E,V i j q*‖Ψ q σ‖^2 ∂ν)+
      (∫q:(S⊕T)→E,D (sp q).2*‖Ψ q σ‖^2 ∂ν)+
      ((2*AExt+2/L)*(external.card:ℝ))*(∫q:(S⊕T)→E,‖Ψ q σ‖^2 ∂ν):=(H σ).2.2.2.2
    have HH:=Finset.sum_le_sum (s:=(Finset.univ:Finset ((S⊕T)→Fin 2))) (fun σ _=>hOne σ)
    simp_rw [Finset.sum_add_distrib,div_eq_mul_inv] at HH
    rw [←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum] at HH
    simpa only [H0,DE,mass,londonSpinfulAssignedNeutralShiftedForm,londonSpinfulMass,div_eq_mul_inv] using HH
#print axioms actual_london_spinful_moving_point_defect_paid
end
end LondonLower
