import ASEPFiniteRangeSymmetricBackwardDynkinIdentity
import ASEPActualPalmSymmetricCylinderIntervalFourthMaximal
import ASEPFiniteRangeBackwardDynkinFourthMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeSymmetricCylinderIntervalFourthMaximal (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∃C:ℝ,0≤C∧∀r dT:NNReal,∀ε:ℝ,0<ε→
    (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤dT∧ε < |asepFiniteRangeSymmetricCylinderAdditive D ρ p V g (r+t) a-asepFiniteRangeSymmetricCylinderAdditive D ρ p V g r a| }≤
      ENNReal.ofReal (C*((dT:ℝ)^2+(dT:ℝ))/ε^4):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let K:=asepFiniteRangeMarkedCylinderIncrementBoundConst D ρ p V g
  let J:=‖asepFiniteRangeMarkedCylinderBracketObs D ρ p V g‖
  let K':=asepFiniteRangeMarkedCylinderIncrementBoundConst D ρ (fun z=>p (-z)) V g
  let J':=‖asepFiniteRangeMarkedCylinderBracketObs D ρ (fun z=>p (-z)) V g‖
  let C:=16*(4*J^2+3*K^2*J+4*J'^2+3*K'^2*J')
  have hK:0≤K:=by unfold K asepFiniteRangeMarkedCylinderIncrementBoundConst;positivity
  have hK':0≤K':=by unfold K' asepFiniteRangeMarkedCylinderIncrementBoundConst;positivity
  have hJ:0≤J:=norm_nonneg _
  have hJ':0≤J':=norm_nonneg _
  refine ⟨C,by unfold C;positivity,?_⟩
  intro r dT ε hε
  let T:=r+dT
  let I:=asepFiniteRangeSymmetricCylinderAdditive D ρ p V g
  let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g
  let N:=asepFiniteRangeBackwardEnvDynkin D ρ p V g T
  let F:=fun t a=>I (r+t) a-I r a
  have hnonempty:(actualPalmDenseMaximalTimes dT).Nonempty:=⟨⟨dT,le_rfl⟩,Or.inr rfl⟩
  obtain ⟨τ,hτ⟩:=(actualPalmDenseMaximalTimesCountable dT).exists_eq_range hnonempty
  let times:=fun n:ℕ=>(τ n).1
  have ht:∀n,times n≤dT:=fun n=>(τ n).2
  let σ:ℕ→NNReal:=fun n => match n with
    | 0 => dT
    | n+1 => dT-times n
  have hσ:∀n,σ n≤dT:=by intro n;cases n <;> simp [σ]
  have hEq:∀ᵐa ∂μ,∀n:ℕ,2*F (times n) a=M (r+times n) a-M r a+N dT a-N (dT-times n) a:=by
    have H:∀ᵐa ∂μ,∀n:ℕ,2*I (r+times n) a=M (r+times n) a+N T a-N (T-(r+times n)) a:=by
      rw [ae_all_iff]
      exact fun n=>asepFiniteRangeSymmetricCylinderBackwardIdentityAE D ρ hρ hρ1 p hp hpos V g T _ (add_le_add_left (ht n) r)
    filter_upwards [H,asepFiniteRangeSymmetricCylinderBackwardIdentityAE D ρ hρ hρ1 p hp hpos V g T r (le_add_of_nonneg_right (zero_le _))] with a ha hr
    intro n
    have h1:T-r=dT:=by unfold T;exact add_tsub_cancel_left _ _
    have h2:T-(r+times n)=dT-times n:=by unfold T;rw [add_tsub_add_eq_tsub_left]
    rw [h1] at hr
    have h:=ha n
    rw [h2] at h
    unfold F
    change 2*(I (r+times n) a-I r a)=_
    linarith
  let A:={a|∃t:NNReal,t≤dT∧ε < |F t a|}
  let E1:={a|∃t:NNReal,t≤dT∧ε/2 < |M (r+t) a-M r a|}
  let E2:={a|∃n:ℕ,ε/2 < |N (σ n) a|}
  have hIncl:∀ᵐa ∂μ,a∈A→a∈E1∪E2:=by
    filter_upwards [hEq] with a ha hA
    by_contra hno
    have hM:∀t:NNReal,t≤dT→|M (r+t) a-M r a|≤ε/2:=fun t ht=>le_of_not_gt (fun h=>hno (Or.inl ⟨t,ht,h⟩))
    have hN:∀n,|N (σ n) a|≤ε/2:=fun n=>le_of_not_gt (fun h=>hno (Or.inr ⟨n,h⟩))
    have hRC:=actualPalmRightContinuousShift I a (fun t ht=>asepFiniteRangeSymmetricCylinderAdditiveRightContinuous D ρ p V g a t ht) r
    obtain ⟨s,hs,hbad⟩:=(actualPalmDenseMaximalTimesHit F a dT ε hRC).mp hA
    rw [hτ] at hs
    obtain ⟨n,rfl⟩:=hs
    have H:=congrArg abs (ha n)
    rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at H
    have H1:=abs_sub_le (M (r+times n) a-M r a+N dT a) 0 (N (dT-times n) a)
    simp only [sub_zero,zero_sub,abs_neg] at H1
    have H2:=abs_add_le (M (r+times n) a-M r a) (N dT a)
    have hN0:|N dT a|≤ε/2:=hN 0
    have hNn:|N (dT-times n) a|≤ε/2:=hN (n+1)
    change ε < |F (times n) a| at hbad
    linarith [hM (times n) (ht n)]
  have H1:=asepFiniteRangeMarkedCylinderIntervalFourthMaximal D hD ρ hρ hρ1 p hp hpos V g hg hReal r dT (ε/2) (by positivity)
  have H2:=asepFiniteRangeBackwardDynkinCountableFourthMaximal D hD hSym ρ hρ hρ1 p hp hpos V g hg hReal T dT (le_add_of_nonneg_left (zero_le r)) σ hσ (ε/2) (by positivity)
  change μ A≤_
  apply (measure_mono_ae hIncl).trans
  apply (measure_union_le E1 E2).trans
  apply (add_le_add H1 H2).trans
  dsimp only
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change (4*J^2*(dT:ℝ)^2+3*K^2*J*(dT:ℝ))/(ε/2)^4+(4*J'^2*(dT:ℝ)^2+3*K'^2*J'*(dT:ℝ))/(ε/2)^4≤C*((dT:ℝ)^2+(dT:ℝ))/ε^4
  apply (le_div_iff₀ (pow_pos hε 4)).mpr
  have he:(ε/2)^4=ε^4/16:=by ring
  rw [he,div_div_eq_mul_div,div_div_eq_mul_div,←add_div,mul_assoc,div_mul_cancel₀ _ (ne_of_gt (pow_pos hε 4))]
  unfold C
  exact actualPalmFourthMaximalConstantBound J K J' K' (dT:ℝ) dT.2 hJ hJ'


#print axioms asepFiniteRangeSymmetricCylinderIntervalFourthMaximal
end
end ASEPTwoPin
