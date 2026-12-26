import LondonActualUniformSpinfulNeutralDefectC6
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Uniform sharp neutral-block C6 lower assembled with the actual
complex spinful moving point-defect coupling, exposing the exact budget
and geometric inequalities used in the construction. A common positive
retained neutral fraction and actual local Dirichlet gaps are
constructed, and large-scale field plus exterior budgets chosen
automatically. This estimate still retains the true defect field
energy, to be paid by the separate physical defect--defect theorem. -/
theorem actual_london_uniform_spinful_neutral_defect_C6_with_budget
    (hDim:Module.finrank ℝ E=3)(hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(e₀:E)(he₀:‖e₀‖=1)
    (p:LondonRadialNormalizedBlob μ){δ M penalty:ℝ}(hδ:0<δ)(hM:0<M)(hPenalty:0<penalty):
    ∀C₀:ℝ,0≤C₀→∃L R₀:ℝ,0<L ∧ 1<R₀ ∧
    2*((1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1))/(M*L))≤penalty ∧
    (∀s:ℝ,R₀≤s→L≤24*Real.log s ∧ (M+1)*(24*Real.log s)+M*L≤s/100) ∧
    ∀(S T J:Type v)[Fintype S][DecidableEq S][Fintype T][DecidableEq T][Fintype J][DecidableEq J],
    ∀(y:S→E)(s:S→ℝ),(∀i,R₀≤s i)→(∀i j,i≠j→s i≤dist (y i) (y j))→
    let ell:=fun i=>24*Real.log (s i)
    let d:=fun i=>C₀/(ell i)^2
    let C6:=londonActualCanonicalC6 μ hDim b e₀ he₀
    let W6:=londonWeight (fun i j=>dist (y i) (y j))
    ∀(U:S→E→ℝ),∀hU:∀i,Measurable (U i),
    (∀i x,0≤U i x ∧ U i x≤d i)→(∀i x,‖x‖≤ell i/2→U i x=0)→
    (∀i (A:E≃ₗᵢ[ℝ] E) x,U i (A x)=U i x)→
    let e:=fun i=>londonNeutralDirichletInf μ (U i) (ell i)
    (∀i,|e i|≤δ*(s i^6)⁻¹) ∧
    ∀(external:Finset J)(z:J→(T→E)→E)(hz:∀j,Measurable (z j)),
    (∀j,(∃v:E,z j=fun _=>v)∨(∃k:T,∃a:E,z j=fun v=>a+v k))→
    ∀(r w:J→ℝ),(∀j,0<r j)→(∀j∈external,r j=M*L ∧ w j= -1)→
    ∀Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ,
    (∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))→(∀σ,HasCompactSupport (fun q=>Ψ q σ))→
    (∃R:S→ℝ,(∀i,R i<ell i) ∧ ∀q i σ,R i≤‖q (Sum.inl i)‖→Ψ q σ=0)→
    (∀v:T→E,(∀(x:S→E)(σ:(S⊕T)→Fin 2),Ψ ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,v)) σ=0)∨
      (∀i j,j∉external∨z j v∉ball (y i) (M*ell i+ell i+M*L)→
        r j+M*ell i+ell i≤dist (y i) (z j v)))→
    (∀v:T→E,(∀(x:S→E)(σ:(S⊕T)→Fin 2),Ψ ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,v)) σ=0)∨
      (∀i j,j∈external→L/2≤dist (y i) (z j v)))→
    let ν:=londonManyMeasure μ (S⊕T)
    let sp:=londonNeutralSpectatorSplit (E:=E) S T
    let mass:=londonSpinfulMass μ Ψ
    let H0:=londonSpinfulAssignedNeutralShiftedForm μ b U e Ψ
    let NN:=londonSpinfulAssignedNeutralCoulomb μ y Ψ
    let D:=fun v:T→E=>londonCoulombEnergy μ (londonSignedDensity p.ζ w (fun j=>z j v) r Finset.univ)
    let DE:=∑σ:(S⊕T)→Fin 2,∫q:(S⊕T)→E,D (sp q).2*‖Ψ q σ‖^2 ∂ν
    let V:=fun i j q=>w j*(londonCoulombKernel (y i) (z j (sp q).2)-
      londonCoulombKernel (y i+q (Sum.inl i)) (z j (sp q).2))
    0≤DE ∧
    -mass*W6*(C6+δ)+DE/2≤H0+NN+
      (∑σ:(S⊕T)→Fin 2,∑i:S,∑j:J,∫q:(S⊕T)→E,V i j q*‖Ψ q σ‖^2 ∂ν)+DE+
      ((penalty+2/L)*(external.card:ℝ))*mass:=by
  intro C₀ hC₀
  obtain ⟨θ,hθ,hθ1,hNeutral⟩:=actual_london_uniform_spinful_neutral_spectator_C6 μ hDim hVolume b e₀ he₀ hδ
  obtain ⟨R1,hR1,hN⟩:=hNeutral C₀ hC₀
  obtain ⟨γ,hγ,hFamily⟩:=actual_london_neutral_uniform_family μ hDim b
  obtain ⟨L0,hL0,hLocal⟩:=hFamily C₀ hC₀ 1 one_pos
  let C:=1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1)
  have hC:0≤C:=by unfold C;have :=p.Bnonnegative;positivity
  have hI:0≤∫x:E,(p.ζ x)^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  obtain ⟨L,hL,hField,hGapPay,hExtPay,R2,hR2,hScale⟩:=actual_london_defect_large_scale_budget hI hC hM (show 0<γ/4 by positivity) hθ hPenalty
  let R₀:=max R1 (max R2 (Real.exp (L0/24)))
  refine ⟨L,R₀,hL,hR1.trans_le (le_max_left _ _),hExtPay,?_,?_⟩
  · intro s hs
    exact hScale s ((le_max_left _ _).trans ((le_max_right _ _).trans hs))
  intro S T J _ _ _ _ _ _ y s hs hsep ell d C6 W6 U hU hUB hInner hRot e
  have hs1(i:S):R1≤s i:=(le_max_left _ _).trans (hs i)
  have hs2(i:S):R2≤s i:=(le_max_left _ _).trans ((le_max_right _ _).trans (hs i))
  have hEll(i:S):L≤ell i:=(hScale _ (hs2 i)).1
  have hSmall(i:S):M*ell i+ell i+M*L≤s i/100:=by
    have H:=(hScale _ (hs2 i)).2
    change (M+1)*ell i+M*L≤s i/100 at H
    linarith only [H]
  have hL0i(i:S):L0≤ell i:=by
    have H:Real.exp (L0/24)≤s i:=(le_max_right _ _).trans ((le_max_right _ _).trans (hs i))
    have Hlog:=Real.log_le_log (Real.exp_pos _) H
    rw [Real.log_exp] at Hlog
    change L0≤24*Real.log (s i)
    linarith only [Hlog]
  have hs0(i:S):0<s i:=(zero_lt_one.trans hR1).trans_le (hs1 i)
  obtain ⟨hBase,hNeutralLo⟩:=hN S T y s hs1 hsep U hU hUB hInner hRot
  refine ⟨hBase,?_⟩
  intro external z hz hSource r w hr hExt Ψ hΨ hΨS hSupport hGeom hOut ν sp mass H0 NN D DE V
  obtain ⟨R,hR,hLoc⟩:=hSupport
  have hu0(i:S):=hLocal (ell i) (hL0i i) (U i) (hU i) (hUB i) (hInner i) (hRot i)
  choose u hu hMu hE hPos hEerr hDerr hMoment hRad hSpectral using hu0
  let AExt:=C/(M*L)
  have hAExt:0≤AExt:=div_nonneg hC (mul_nonneg hM.le hL.le)
  have hExtBound(j:J)(hj:j∈external):|w j| *(r j)⁻¹*(1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1))≤AExt:=by
    rw [(hExt j hj).1,(hExt j hj).2,abs_neg,abs_one,one_mul]
    unfold AExt
    change (M*L)⁻¹*C≤C/(M*L)
    rw [div_eq_mul_inv,mul_comm]
  have hGapPay':(Real.sqrt L)⁻¹/(γ/4)≤θ:=hGapPay.trans (by linarith)
  have H:=actual_london_spinful_moving_point_defect_paid μ hDim b p external z hz hSource r w hr y s ell hs0 hsep
    hL hM hAExt (show 0<γ/4 by positivity) hθ.le hField hGapPay' hExt hEll hSmall hExtBound
    U d hU (fun i=> (hUB i 0).1.trans (hUB i 0).2) hUB u hu hMu hE hSpectral hRad Ψ hΨ hΨS R hR hLoc hGeom hOut hVolume
  have HN:=hNeutralLo Ψ hΨ hΨS ⟨R,hR,hLoc⟩
  change -mass*W6*(C6+δ)≤(1-θ)*H0+NN at HN
  have hmass:0≤mass:=Finset.sum_nonneg (fun σ _=>integral_nonneg (fun _=>sq_nonneg _))
  have HP:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_right hExtPay (2/L))
    (Nat.cast_nonneg external.card:0≤(external.card:ℝ))) hmass
  refine ⟨H.2.2.1,?_⟩
  have HH:=H.2.2.2
  change -θ*H0+DE/2≤_+DE+((2*AExt+2/L)*(external.card:ℝ))*mass at HH
  linarith only [HN,HH,HP]
#print axioms actual_london_uniform_spinful_neutral_defect_C6_with_budget
end
end LondonLower
