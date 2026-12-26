import LondonActualWithinGroupInteractionLedger
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {P:Type*} [Fintype P] [DecidableEq P] {I:Type*} [Fintype I]

/-- Actual quantitative within-group upper estimate in the true
one-body-plus-neutral-interaction form. The pair variational quality
is stated as a physical source/form inequality and all cutoff
normalizations, cross terms, diagonal excitation cost and
quadratic terms are derived from prior physical endpoints.
This removes the intermediate matching integrability assumption. -/
theorem actual_london_within_group_upper (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0)(hχ'in:∀t≤(1/20:ℝ),χ' t=0)
    {J:ℝ}(hJ:0≤J)(hJd:∀t,|χ' t|≤J)
    (s:S→ℝ)(hs:∀i,0<s i)(y:S→E)
    (ψ:P→E→E→ℝ)(hψ:∀p,ContDiff ℝ 1 (fun z:E×E=>ψ p z.1 z.2))
    (hL:∀p x z,ψ p (-x) z= -ψ p x z)(hRt:∀p x z,ψ p x (-z)= -ψ p x z)
    {L K:ℝ}(hLp:0≤L)(hK:0≤K)(hLs:∀i,L≤s i/20)
    (hSuppL:∀p x z,L≤‖x‖→ψ p x z=0)(hSuppR:∀p x z,L≤‖z‖→ψ p x z=0)
    (hNormψ:∀p,(∫z:E×E,(ψ p z.1 z.2)^2 ∂μ.prod μ)≤K)
    (a d:P→S)(hpair:∀p,a p≠d p)(hDistinct:∀p q,p≠q→({a p,d p}:Finset S)≠{a q,d q})
    {R M δ C6 ε:ℝ}(hR:0<R)(hM:0≤M)(hδ:0≤δ)(hC:0≤C6)(hε:0≤ε)
    (hSep:∀p,R≤‖y (d p)-y (a p)‖)
    (hsa:∀p,s (a p)≤‖y (d p)-y (a p)‖)(hsd:∀p,s (d p)≤‖y (d p)-y (a p)‖)
    (hCard:(Fintype.card P:ℝ)≤M)
    (hβ:∀i,1/2≤londonGroundCutMass μ χ (s i))
    (hTail:∀i,londonGroundTail (s i)≤δ)
    (hNear:∀p, C6-ε≤2*(∫z:E×E,londonC6Source μ
        (‖y (d p)-y (a p)‖⁻¹ • (y (d p)-y (a p))) z*ψ p z.1 z.2 ∂μ.prod μ)-
      londonPairAtomicForm μ b (ψ p)):
    let φ:=fun i:S=>londonGroundCutOrbital μ χ (s i)
    let r:=fun i j:S=>‖y j-y i‖
    let W:=londonCorrelatedGroupTrial μ φ ψ a d r
    let W6:=∑p:P,((r (a p) (d p))^6)⁻¹
    let CErr:=6144*L^3*R⁻¹*((K+1)/2)+64*δ*L^2*((K+1)/2)+8*M*R⁻¹*K+C6*K*M*(R^6)⁻¹
    londonOneBodyForm μ b W+(∫x:S→E,(W x)^2*londonGroupNeutralPotential y a d x ∂Measure.pi (fun _:S=>μ))-
    (∑i:S,londonHydrogenShiftedForm μ (φ i))≤ -(C6-ε-CErr)*W6:=by
  intro φ r W W6 CErr
  let A:=∑i:S,londonHydrogenShiftedForm μ (φ i)
  let B:=londonGroupPairBudget μ ψ a d r
  let N:=fun p:P=>∫z:E×E,(ψ p z.1 z.2)^2 ∂μ.prod μ
  let w:=fun p:P=>((r (a p) (d p))^6)⁻¹
  let c:=fun p:P=>((r (a p) (d p))^3)⁻¹
  let D:=fun p:P=>∫z:E×E,londonC6Source μ (‖y (d p)-y (a p)‖⁻¹ • (y (d p)-y (a p))) z*ψ p z.1 z.2 ∂μ.prod μ
  let T:=fun p:P=>∫z:E×E,φ (a p) z.1*φ (d p) z.2*ψ p z.1 z.2*
      londonNeutralPairPotential (y (d p)-y (a p)) z.1 z.2 ∂μ.prod μ
  let Q:=fun p:P=>londonPairAtomicForm μ b (ψ p)
  have hcp:∀p,0≤c p:=fun p=>by unfold c r; positivity
  have hwp:∀p,0≤w p:=fun p=>by unfold w r; positivity
  have hpNorm:∀p,0≤N p:=fun _=>integral_nonneg (fun _=>sq_nonneg _)
  have hB:0≤B:=Finset.sum_nonneg (fun p _=>mul_nonneg (hwp p) (hpNorm p))
  have hBp:0<1+B:=by linarith
  have hW6:0≤W6:=Finset.sum_nonneg (fun p _=>hwp p)
  have hcl:∀p,c p*c p=w p:=by
    intro p; unfold c w; rw [←pow_two,inv_pow,←pow_mul]
  have hψLp:=fun p:P=>(actual_london_smooth_compact_pair_form_domain μ hDim (ψ p) (hψ p) hLp (hSuppL p) (hSuppR p) b).1
  have hRφ:∀i,0≤londonHydrogenShiftedForm μ (φ i):=fun i=>
    (actual_london_hydrogen_cutoff_energy_bound μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hχ'in hJ hJd (hs i)).1
  have hRead:∀p,Integrable (fun z:E×E=>φ (a p) z.1*φ (d p) z.2*ψ p z.1 z.2*londonNeutralPairPotential (y (d p)-y (a p)) z.1 z.2) (μ.prod μ) ∧
      |T p-c p*D p|≤3072*L^3*(r (a p) (d p)^4)⁻¹*((K+1)/2)+
        16*(londonGroundTail (s (a p))+londonGroundTail (s (d p)))*L^2*c p*((K+1)/2):=by
    intro p
    have H:=actual_london_cutoff_pair_dipole_readout μ hDim χ hχ hχ0 hχ1 hχin hχout (fun z:E×E=>ψ p z.1 z.2)
      (hψLp p) hLp hK (hNormψ p) (hSuppL p) (hSuppR p) (hs (a p)) (hs (d p)) (hLs (a p)) (hLs (d p))
      (hβ (a p)) (hβ (d p)) (y (d p)-y (a p)) (hR.trans_le (hSep p)) (by linarith [hLs (a p),hsa p])
    have hEq:(fun z:E×E=>φ (a p) z.1*φ (d p) z.2*ψ p z.1 z.2*londonNeutralPairPotential (y (d p)-y (a p)) z.1 z.2)=
      fun z:E×E=>ψ p z.1 z.2*φ (a p) z.1*φ (d p) z.2*londonNeutralPairPotential (y (d p)-y (a p)) z.1 z.2:=by funext z; ring
    have hDq:(fun z:E×E=>ψ p z.1 z.2*londonHydrogenOrbital μ z.1*londonHydrogenOrbital μ z.2*londonDipoleAngular
      (‖y (d p)-y (a p)‖⁻¹ • (y (d p)-y (a p))) z.1 z.2)=
        fun z:E×E=>londonC6Source μ (‖y (d p)-y (a p)‖⁻¹ • (y (d p)-y (a p))) z*ψ p z.1 z.2:=by
      funext z; unfold londonC6Source; ring
    refine ⟨?_,?_⟩
    · rw [hEq]; exact H.1
    · unfold T D c r
      rw [hEq,←hDq]
      exact H.2
  have hOB:=(actual_london_smooth_correlated_one_body_form μ hDim b χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out s hs ψ hψ hL hRt L hLp hSuppL hSuppR a d hpair hDistinct r).2
  change londonOneBodyForm μ b W-A=(∑p,w p*(Q p-N p*(londonHydrogenShiftedForm μ (φ (a p))+londonHydrogenShiftedForm μ (φ (d p)))))/(1+B) at hOB
  have hVI:=(actual_london_within_group_interaction_ledger μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out s hs y ψ hψLp hL hRt L
    (fun i=>by linarith [hLs i,hs i]) hSuppL hSuppR a d hpair hDistinct hR hSep hsa hsd (fun p=>(hRead p).1)).2
  let VI:=∫x:S→E,(W x)^2*londonGroupNeutralPotential y a d x ∂Measure.pi (fun _:S=>μ)
  change |VI+2/(1+B)*(∑p,c p*T p)|≤8*(Fintype.card P:ℝ)*R⁻¹*B/(1+B) at hVI
  let CRead:=6144*L^3*R⁻¹*((K+1)/2)+64*δ*L^2*((K+1)/2)
  have hPair:∀p,w p*Q p-2*c p*T p≤ w p*(-(C6-ε-CRead)):=by
    -- Avoid division by the weight in the subsequent physical energy bound.
    intro p
    have hrp:0<r (a p) (d p):=hR.trans_le (hSep p)
    have hInv:(r (a p) (d p))⁻¹≤R⁻¹:=(inv_le_inv₀ hrp hR).2 (hSep p)
    have hCrel:c p*(r (a p) (d p))⁻¹=(r (a p) (d p)^4)⁻¹:=by
      unfold c; rw [←mul_inv,←pow_succ]
    have hRead2:|T p-c p*D p|≤ c p*(CRead/2):=by
      have H:=(hRead p).2
      rw [←hCrel] at H
      have hS:londonGroundTail (s (a p))+londonGroundTail (s (d p))≤2*δ:=by linarith [hTail (a p),hTail (d p)]
      calc
        _≤3072*L^3*(c p*(r (a p) (d p))⁻¹)*((K+1)/2)+
            16*(londonGroundTail (s (a p))+londonGroundTail (s (d p)))*L^2*c p*((K+1)/2):=H
        _≤3072*L^3*(c p*R⁻¹)*((K+1)/2)+16*(2*δ)*L^2*c p*((K+1)/2):=by gcongr
        _=_:=by unfold CRead; ring
    have hLow:c p*D p-T p≤c p*(CRead/2):=by
      have H:-(T p-c p*D p)≤|T p-c p*D p|:=neg_le_abs _
      linarith [H.trans hRead2]
    have H:=mul_le_mul_of_nonneg_left hLow (mul_nonneg (by norm_num:0≤(2:ℝ)) (hcp p))
    have HH:2*w p*D p-2*c p*T p≤w p*CRead:=by
      change 2*c p*(c p*D p-T p)≤2*c p*(c p*(CRead/2)) at H
      rw [show 2*c p*(c p*D p-T p)=2*(c p*c p)*D p-2*c p*T p by ring,
          show 2*c p*(c p*(CRead/2))=(c p*c p)*CRead by ring,hcl p] at H
      exact H
    have hNear':C6-ε≤2*D p-Q p:=hNear p
    have hNear2:=mul_le_mul_of_nonneg_left hNear' (hwp p)
    nlinarith only [HH,hNear2]
  have hPair2:∀p,w p*(Q p-N p*(londonHydrogenShiftedForm μ (φ (a p))+londonHydrogenShiftedForm μ (φ (d p))))-2*c p*T p≤
       w p*(-(C6-ε-CRead)):=by
    intro p
    have hN:=mul_nonneg (hwp p) (mul_nonneg (hpNorm p) (add_nonneg (hRφ (a p)) (hRφ (d p))))
    nlinarith only [hPair p,hN]
  have hSum:=Finset.sum_le_sum (s:=Finset.univ) (fun p _=>hPair2 p)
  rw [Finset.sum_sub_distrib,←Finset.sum_mul] at hSum
  have h2sum:(∑p:P,2*c p*T p)=2*(∑p:P,c p*T p):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h2sum] at hSum
  change _≤W6*(-(C6-ε-CRead)) at hSum
  have hBmax:B≤K*W6:=by
    unfold B londonGroupPairBudget W6
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _=>by rw [mul_comm K]; exact mul_le_mul_of_nonneg_left (hNormψ p) (hwp p))
  have hWmax:W6≤M*(R^6)⁻¹:=by
    have hWpt:∀p,w p≤(R^6)⁻¹:=fun p=>(inv_le_inv₀ (pow_pos (hR.trans_le (hSep p)) 6) (pow_pos hR 6)).2
      (pow_le_pow_left₀ hR.le (hSep p) 6)
    calc
      _≤∑p:P,(R^6)⁻¹:=Finset.sum_le_sum (fun p _=>hWpt p)
      _=(Fintype.card P:ℝ)*(R^6)⁻¹:=by simp [nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right hCard (by positivity)
  have hErrQ:8*(Fintype.card P:ℝ)*R⁻¹*B≤8*M*R⁻¹*K*W6:=by
    have H:=mul_le_mul_of_nonneg_right hCard (mul_nonneg (inv_nonneg.mpr hR.le) hB)
    have HH:=mul_le_mul_of_nonneg_left hBmax (mul_nonneg hM (inv_nonneg.mpr hR.le))
    nlinarith only [H,HH]
  have hNormErr:C6*B≤C6*K*M*(R^6)⁻¹:=by
    have H:=mul_le_mul_of_nonneg_left hWmax hK
    have HH:=mul_le_mul_of_nonneg_left (hBmax.trans H) hC
    convert HH using 1 <;> ring
  have hVupper:= (le_abs_self _).trans hVI
  have hTotal:londonOneBodyForm μ b W+VI-A≤
      (-(C6-ε-CRead)*W6+8*M*R⁻¹*K*W6)/(1+B):=by
    have H1:= (div_le_div_of_nonneg_right hSum hBp.le)
    have H2:= (div_le_div_of_nonneg_right hErrQ hBp.le)
    -- both physical ledgers have the same literal denominator
    rw [sub_div,←hOB] at H1
    have hCI:2/(1+B)*(∑p,c p*T p)=(2*(∑p,c p*T p))/(1+B):=by ring
    rw [hCI] at hVupper
    rw [add_div,mul_comm (-(C6-ε-CRead)) W6]
    linarith only [H1,H2,hVupper]
  change londonOneBodyForm μ b W+VI-A≤_
  apply hTotal.trans
  let Eerr:=ε+CRead+8*M*R⁻¹*K
  let Nerr:=C6*K*M*(R^6)⁻¹
  have hEpos:0≤Eerr:=by unfold Eerr CRead; positivity
  have hNpos:0≤Nerr:=by unfold Nerr; positivity
  have hNC:0≤Nerr-C6*B:=sub_nonneg.mpr hNormErr
  have hPos:0≤(Nerr-C6*B+Eerr*B+Nerr*B)*W6:=
    mul_nonneg (add_nonneg (add_nonneg hNC (mul_nonneg hEpos hB)) (mul_nonneg hNpos hB)) hW6
  have hDiff:-(C6-ε-CErr)*W6*(1+B)-(-(C6-ε-CRead)*W6+8*M*R⁻¹*K*W6)=
      (Nerr-C6*B+Eerr*B+Nerr*B)*W6:=by unfold CErr CRead Eerr Nerr; ring
  rw [div_le_iff₀ hBp]
  rw [←hDiff] at hPos
  linarith only [hPos]

#print axioms actual_london_within_group_upper
end
end LondonLower
