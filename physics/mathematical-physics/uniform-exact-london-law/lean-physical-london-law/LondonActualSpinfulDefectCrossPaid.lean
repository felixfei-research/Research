import LondonActualAssignedDefectCrossPaid
import LondonActualSpinfulIonicShellPaid
import LondonActualMovingDefectFieldPaid
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T I:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T][Fintype I][DecidableEq I]

/-- Actual defect--defect Coulomb field payment for every complex spin
component of the true physical wave and hence for the complete spin sum. -/
theorem actual_london_spinful_defect_cross_paid (hDim:Module.finrank ℝ E=3)
    (p:LondonRadialNormalizedBlob μ)(y:I→E)(a:T→E)(home:T→Option I)(s ell:I→ℝ)
    {M L:ℝ}(hM:0<M)(hL:0<L)
    (hMbig:36*(1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1))≤M)
    (hs:∀i,0<s i)(hEll:∀i,L≤ell i)(hsep:∀i k,i≠k→s i≤dist (y i) (y k))
    (hSmall:∀i,(M+1)*ell i≤s i/100)(hSmallExt:∀i,M*ell i+M*L≤s i/100)
    (hIonic:∀i,londonIonicElectronCount home i≠1)
    (Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)
    (hΨ:∀σ,Continuous (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))
    (hAssigned:∀q σ,Ψ q σ≠0→∀j i,home j=some i→dist (a j+q (Sum.inr j)) (y i)≤ell i)
    (hOut:∀q σ,Ψ q σ≠0→∀j,home j=none→∀i,L/2≤dist (y i) (a j+q (Sum.inr j)))
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3):
    let ν:=londonManyMeasure μ (S⊕T)
    let mass:=londonSpinfulMass μ Ψ
    let z:=fun q:((S⊕T)→E)=>fun j:T=>a j+q (Sum.inr j)
    let loc:=fun q=>londonDefectLocation y (z q)
    let R:=londonDefectRadius home (fun i=>M*ell i) (M*L)
    let D:=fun q=>londonCoulombEnergy μ (londonSignedDensity p.ζ londonDefectWeight (loc q) R Finset.univ)
    let Cross:=fun q=>londonDefectCross home (fun b c=>londonCoulombKernel (loc q b) (loc q c))
    let Res:=fun i q=>londonIonicReservedRepulsion (z q) home i
    let C:=1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1)
    let err:=C/(M*L)*(∑i:I,|(londonIonicElectronCount home i:ℝ)-1|)+
      (C/(M*L)+2/L)*(Fintype.card {j:T//home j=none}:ℝ)
    (∀σ:(S⊕T)→Fin 2,Integrable (fun q=>D q*‖Ψ q σ‖^2) ν ∧
      Integrable (fun q=>Cross q*‖Ψ q σ‖^2) ν ∧
      (∀i:I,Integrable (fun q=>Res i q*‖Ψ q σ‖^2) ν)) ∧
    (∑σ:(S⊕T)→Fin 2,∫q:(S⊕T)→E,D q*‖Ψ q σ‖^2 ∂ν)≤
      (∑σ:(S⊕T)→Fin 2,∫q:(S⊕T)→E,Cross q*‖Ψ q σ‖^2 ∂ν)+
      (∑σ:(S⊕T)→Fin 2,∑i:I,∫q:(S⊕T)→E,Res i q*‖Ψ q σ‖^2 ∂ν)+err*mass:=by
  intro ν mass z loc R D Cross Res C err
  have hOne(σ:(S⊕T)→Fin 2):
      (Integrable (fun q=>D q*‖Ψ q σ‖^2) ν ∧ Integrable (fun q=>Cross q*‖Ψ q σ‖^2) ν ∧
      (∀i:I,Integrable (fun q=>Res i q*‖Ψ q σ‖^2) ν)) ∧
      (∫q:(S⊕T)→E,D q*‖Ψ q σ‖^2 ∂ν)≤(∫q:(S⊕T)→E,Cross q*‖Ψ q σ‖^2 ∂ν)+
      (∑i:I,∫q:(S⊕T)→E,Res i q*‖Ψ q σ‖^2 ∂ν)+err*(∫q:(S⊕T)→E,‖Ψ q σ‖^2 ∂ν):=by
    let F:=fun q=>Ψ q σ
    let f:=fun q=>(F q).re
    let g:=fun q=>(F q).im
    have hf:Continuous f:=Complex.continuous_re.comp (hΨ σ)
    have hg:Continuous g:=Complex.continuous_im.comp (hΨ σ)
    have hfS:HasCompactSupport f:=(hΨS σ).comp_left (g:=Complex.re) (by simp)
    have hgS:HasCompactSupport g:=(hΨS σ).comp_left (g:=Complex.im) (by simp)
    have hfN(q:((S⊕T)→E))(h:f q≠0):Ψ q σ≠0:=by intro hh;apply h;simp [f,F,hh]
    have hgN(q:((S⊕T)→E))(h:g q≠0):Ψ q σ≠0:=by intro hh;apply h;simp [g,F,hh]
    have HF:=actual_london_assigned_defect_cross_paid μ hDim p y a home s ell hM hL hMbig hs hEll hsep hSmall hSmallExt hIonic
      f hf hfS (fun q h=>hAssigned q σ (hfN q h)) (fun q h=>hOut q σ (hfN q h)) hVolume
    have HG:=actual_london_assigned_defect_cross_paid μ hDim p y a home s ell hM hL hMbig hs hEll hsep hSmall hSmallExt hIonic
      g hg hgS (fun q h=>hAssigned q σ (hgN q h)) (fun q h=>hOut q σ (hgN q h)) hVolume
    have hSplit(W:((S⊕T)→E)→ℝ)(h1:Integrable (fun q=>W q*(f q)^2) ν)(h2:Integrable (fun q=>W q*(g q)^2) ν):
        Integrable (fun q=>W q*‖F q‖^2) ν ∧
        (∫q:(S⊕T)→E,W q*‖F q‖^2 ∂ν)=(∫q:(S⊕T)→E,W q*(f q)^2 ∂ν)+(∫q:(S⊕T)→E,W q*(g q)^2 ∂ν):=by
      simp_rw [london_complex_norm_sq_real_imag,mul_add]
      exact ⟨h1.add h2,integral_add h1 h2⟩
    have hD:=hSplit D HF.1 HG.1
    have hC:=hSplit Cross HF.2.1 HG.2.1
    have hR(i:I):=hSplit (Res i) (HF.2.2.1 i) (HG.2.2.1 i)
    have hfL:MemLp f 2 ν:=hf.memLp_of_hasCompactSupport hfS
    have hgL:MemLp g 2 ν:=hg.memLp_of_hasCompactSupport hgS
    have hM:(∫q:(S⊕T)→E,‖F q‖^2 ∂ν)=(∫q:(S⊕T)→E,(f q)^2 ∂ν)+(∫q:(S⊕T)→E,(g q)^2 ∂ν):=by
      simp_rw [london_complex_norm_sq_real_imag]
      exact integral_add hfL.integrable_sq hgL.integrable_sq
    refine ⟨⟨hD.1,hC.1,fun i=>(hR i).1⟩,?_⟩
    rw [hD.2,hC.2,hM]
    have hRRead(i:I):(∫q:(S⊕T)→E,Res i q*‖F q‖^2 ∂ν)=
      (∫q:(S⊕T)→E,Res i q*(f q)^2 ∂ν)+(∫q:(S⊕T)→E,Res i q*(g q)^2 ∂ν):=(hR i).2
    change _≤_+ (∑i:I,∫q:(S⊕T)→E,Res i q*‖F q‖^2 ∂ν)+_
    simp_rw [hRRead,Finset.sum_add_distrib]
    have H1:=HF.2.2.2
    have H2:=HG.2.2.2
    change (∫q:(S⊕T)→E,D q*(f q)^2 ∂ν)≤(∫q:(S⊕T)→E,Cross q*(f q)^2 ∂ν)+
      (∑i:I,∫q:(S⊕T)→E,Res i q*(f q)^2 ∂ν)+err*(∫q:(S⊕T)→E,(f q)^2 ∂ν) at H1
    change (∫q:(S⊕T)→E,D q*(g q)^2 ∂ν)≤(∫q:(S⊕T)→E,Cross q*(g q)^2 ∂ν)+
      (∑i:I,∫q:(S⊕T)→E,Res i q*(g q)^2 ∂ν)+err*(∫q:(S⊕T)→E,(g q)^2 ∂ν) at H2
    linarith only [H1,H2]
  refine ⟨fun σ=>(hOne σ).1,?_⟩
  have H:=Finset.sum_le_sum (s:=(Finset.univ:Finset ((S⊕T)→Fin 2))) (fun σ _=>(hOne σ).2)
  simp_rw [Finset.sum_add_distrib] at H
  rw [←Finset.mul_sum] at H
  exact H
#print axioms actual_london_spinful_defect_cross_paid
end
end LondonLower
