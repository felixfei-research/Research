import ASEPActualPalmBackwardDynkinFourthMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmFourthMaximalConstantBound (J K J' K' d:ℝ) (hd:0≤d)
    (hj:0≤J) (hj':0≤J'):
    (4*(J^2*d^2)+3*K^2*J*d)*16+(4*J'^2*d^2+3*K'^2*J'*d)*16 ≤
      16*(4*J^2+3*K^2*J+4*J'^2+3*K'^2*J')*(d^2+d):=by
  have h1:0≤4*J^2*d:=by positivity
  have h2:0≤4*J'^2*d:=by positivity
  have h3:0≤3*K^2*J*d^2:=by positivity
  have h4:0≤3*K'^2*J'*d^2:=by positivity
  linarith only [h1,h2,h3,h4]

theorem actualPalmSymmetricCylinderIntervalFourthMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∃C:ℝ,0≤C∧∀r D:NNReal,∀ε:ℝ,0<ε→
    (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤D∧ε < |actualPalmSymmetricCylinderAdditive ρ p V g (r+t) a-actualPalmSymmetricCylinderAdditive ρ p V g r a| }≤
      ENNReal.ofReal (C*((D:ℝ)^2+(D:ℝ))/ε^4):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let K:=actualPalmMarkedCylinderIncrementBoundConst ρ p V g
  let J:=‖actualPalmMarkedCylinderBracketObs ρ p V g‖
  let K':=actualPalmMarkedCylinderIncrementBoundConst ρ (actualPalmReflectRate p) V g
  let J':=‖actualPalmMarkedCylinderBracketObs ρ (actualPalmReflectRate p) V g‖
  let C:=16*(4*J^2+3*K^2*J+4*J'^2+3*K'^2*J')
  have hK:0≤K:=by unfold K actualPalmMarkedCylinderIncrementBoundConst;positivity
  have hK':0≤K':=by unfold K' actualPalmMarkedCylinderIncrementBoundConst;positivity
  have hJ:0≤J:=norm_nonneg _
  have hJ':0≤J':=norm_nonneg _
  refine ⟨C,by unfold C;positivity,?_⟩
  intro r D ε hε
  let T:=r+D
  let I:=actualPalmSymmetricCylinderAdditive ρ p V g
  let M:=actualPalmMarkedEnvMartingale ρ p V g
  let N:=actualPalmBackwardEnvDynkin ρ p V g T
  let F:=fun t a=>I (r+t) a-I r a
  have hnonempty:(actualPalmDenseMaximalTimes D).Nonempty:=⟨⟨D,le_rfl⟩,Or.inr rfl⟩
  obtain ⟨τ,hτ⟩:=(actualPalmDenseMaximalTimesCountable D).exists_eq_range hnonempty
  let times:=fun n:ℕ=>(τ n).1
  have ht:∀n,times n≤D:=fun n=>(τ n).2
  let σ:ℕ→NNReal:=fun n => match n with
    | 0 => D
    | n+1 => D-times n
  have hσ:∀n,σ n≤D:=by intro n;cases n <;> simp [σ]
  have hEq:∀ᵐa ∂μ,∀n:ℕ,2*F (times n) a=M (r+times n) a-M r a+N D a-N (D-times n) a:=by
    have H:∀ᵐa ∂μ,∀n:ℕ,2*I (r+times n) a=M (r+times n) a+N T a-N (T-(r+times n)) a:=by
      rw [ae_all_iff]
      exact fun n=>actualPalmSymmetricCylinderBackwardIdentityAE ρ hρ hρ1 p hp hpos V g T _ (add_le_add_left (ht n) r)
    filter_upwards [H,actualPalmSymmetricCylinderBackwardIdentityAE ρ hρ hρ1 p hp hpos V g T r (le_add_of_nonneg_right (zero_le _))] with a ha hr
    intro n
    have h1:T-r=D:=by unfold T;exact add_tsub_cancel_left _ _
    have h2:T-(r+times n)=D-times n:=by unfold T;rw [add_tsub_add_eq_tsub_left]
    rw [h1] at hr
    have h:=ha n
    rw [h2] at h
    unfold F
    change 2*(I (r+times n) a-I r a)=_
    linarith
  let A:={a|∃t:NNReal,t≤D∧ε < |F t a|}
  let E1:={a|∃t:NNReal,t≤D∧ε/2 < |M (r+t) a-M r a|}
  let E2:={a|∃n:ℕ,ε/2 < |N (σ n) a|}
  have hIncl:∀ᵐa ∂μ,a∈A→a∈E1∪E2:=by
    filter_upwards [hEq] with a ha hA
    by_contra hno
    have hM:∀t:NNReal,t≤D→|M (r+t) a-M r a|≤ε/2:=fun t ht=>le_of_not_gt (fun h=>hno (Or.inl ⟨t,ht,h⟩))
    have hN:∀n,|N (σ n) a|≤ε/2:=fun n=>le_of_not_gt (fun h=>hno (Or.inr ⟨n,h⟩))
    have hRC:=actualPalmRightContinuousShift I a (fun t ht=>actualPalmSymmetricCylinderAdditiveRightContinuous ρ p V g a t ht) r
    obtain ⟨s,hs,hbad⟩:=(actualPalmDenseMaximalTimesHit F a D ε hRC).mp hA
    rw [hτ] at hs
    obtain ⟨n,rfl⟩:=hs
    have H:=congrArg abs (ha n)
    rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at H
    have H1:=abs_sub_le (M (r+times n) a-M r a+N D a) 0 (N (D-times n) a)
    simp only [sub_zero,zero_sub,abs_neg] at H1
    have H2:=abs_add_le (M (r+times n) a-M r a) (N D a)
    have hN0:|N D a|≤ε/2:=hN 0
    have hNn:|N (D-times n) a|≤ε/2:=hN (n+1)
    change ε < |F (times n) a| at hbad
    linarith [hM (times n) (ht n)]
  have H1:=actualPalmMarkedCylinderIntervalFourthMaximal ρ hρ hρ1 p hp hpos V g hg hReal r D (ε/2) (by positivity)
  have H2:=actualPalmBackwardDynkinCountableFourthMaximal ρ hρ hρ1 p hp hpos V g hg hReal T D (le_add_of_nonneg_left (zero_le r)) σ hσ (ε/2) (by positivity)
  change μ A≤_
  apply (measure_mono_ae hIncl).trans
  apply (measure_union_le E1 E2).trans
  apply (add_le_add H1 H2).trans
  dsimp only
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change (4*J^2*(D:ℝ)^2+3*K^2*J*(D:ℝ))/(ε/2)^4+(4*J'^2*(D:ℝ)^2+3*K'^2*J'*(D:ℝ))/(ε/2)^4≤C*((D:ℝ)^2+(D:ℝ))/ε^4
  apply (le_div_iff₀ (pow_pos hε 4)).mpr
  have he:(ε/2)^4=ε^4/16:=by ring
  rw [he,div_div_eq_mul_div,div_div_eq_mul_div,←add_div,mul_assoc,div_mul_cancel₀ _ (ne_of_gt (pow_pos hε 4))]
  unfold C
  exact actualPalmFourthMaximalConstantBound J K J' K' (D:ℝ) D.2 hJ hJ'


#print axioms actualPalmFourthMaximalConstantBound
#print axioms actualPalmSymmetricCylinderIntervalFourthMaximal
end
end ASEPTwoPin
