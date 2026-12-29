import ASEPActualDegreeOneCompletedDirectionResidualDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualDegreeOneCloudInnerSingleton (w:JointOrbitSeq) (v:GlobalCloudL2):
    inner ℂ (actualDegreeOneCloudLp w) v=∑'a:Site,star (w (actualPalmSiteIndex a))*v {a}:=by
  rw [lp.inner_eq_tsum]
  let F:=fun B:Finset Site=>inner ℂ (actualDegreeOneCloudLp w B) (v B)
  have hi:Function.Injective (fun a:Site=>({a}:Finset Site)):=fun _ _ h=>Finset.singleton_inj.mp h
  have hs:Function.support F⊆Set.range (fun a:Site=>({a}:Finset Site)):=by
    intro B h
    by_cases hc:B.card=1
    · obtain ⟨a,rfl⟩:=Finset.card_eq_one.mp hc
      exact ⟨a,rfl⟩
    · apply False.elim
      exact h (by unfold F;change inner ℂ (actualDegreeOneCloudCoeff w B) (v B)=0;simp [actualDegreeOneCloudCoeff,hc])
  change (∑' B,F B)=_
  rw [←hi.tsum_eq hs]
  apply tsum_congr
  intro a
  unfold F
  change inner ℂ (actualDegreeOneCloudCoeff w {a}) (v {a})=_
  rw [actualDegreeOneCloudCoeff_singleton,RCLike.inner_apply,mul_comm]
  rfl

theorem actualDegreeOneCloudInnerExact (w u:JointOrbitSeq):
    inner ℂ (actualDegreeOneCloudLp w) (actualDegreeOneCloudLp u)=inner ℂ w u:=by
  rw [actualDegreeOneCloudInnerSingleton,lp.inner_eq_tsum,←jointIndexEquiv.tsum_eq (fun a:Site=>star (w (actualPalmSiteIndex a))*actualDegreeOneCloudLp u {a})]
  apply tsum_congr
  intro q
  change star (w (actualPalmSiteIndex (q 0,q 1)))*actualDegreeOneCloudCoeff u {(q 0,q 1)}=inner ℂ (w q) (u q)
  rw [actualDegreeOneCloudCoeff_singleton,show actualPalmSiteIndex (q 0,q 1)=q by funext i;fin_cases i <;> rfl,RCLike.inner_apply,mul_comm]
  rfl

def actualDegreeOneCompletedDirectionPoint (ρ:ℝ) (u:JointOrbitSeq) (j:TaggedShiftKind) (a:Site):ℂ:=
  (1-(ρ:ℂ))*actualDegreeOneCompletedMove u j a+
    actualDegreeOneCompletedMove u (actualPalmReverseTagKind j) a-
    (1-(ρ:ℂ))*(actualDegreeOneCompletedPin u j a+actualDegreeOneCompletedPin u (actualPalmReverseTagKind j) a)-
    ((1-(ρ:ℂ))*(u (actualPalmSiteIndex (a+actualPalmDirection j))-u (actualPalmSiteIndex a))+
      (u (actualPalmSiteIndex (a-actualPalmDirection j))-u (actualPalmSiteIndex a)))

theorem actualDegreeOneCompletedDirectionPointPair (ρ:ℝ) (u w:JointOrbitSeq) (j:TaggedShiftKind) (R:Finset Site)
    (hR:∀a∉R,w (actualPalmSiteIndex a)=0):
    (∑a∈R,star (w (actualPalmSiteIndex a))*actualDegreeOneCompletedDirectionPoint ρ u j a)=
      actualDegreeOneCompletedDirectionResidual ρ u w j:=by
  let f:=fun x=>u (actualPalmSiteIndex x)
  let g:=fun x=>w (actualPalmSiteIndex x)
  let e:=actualPalmSiteEquiv j
  let t:=Equiv.addRight (actualPalmDirection j)
  have hmove (E:Site≃Site):actualScalarMovePair f g E=∑a∈R,star (g a)*(f (E a)-f a):=by
    unfold actualScalarMovePair
    apply tsum_eq_sum
    intro a ha
    simp [g,hR a ha]
  have hpin:actualDegreeOneCompletedPinPair u w j=
      ∑a∈R,star (g a)*(actualDegreeOneCompletedPin u j a+actualDegreeOneCompletedPin u (actualPalmReverseTagKind j) a):=by
    rw [←actualDegreeOneCompletedPinPairExact]
    apply tsum_eq_sum
    intro a ha
    simp [hR a ha]
  unfold actualDegreeOneCompletedDirectionResidual actualDegreeOneCompletedMoveDefectPair
  rw [actualPalmReverseTagEquiv,←actualDegreeOneFlatReverseEquiv]
  change _=(1-(ρ:ℂ))*(actualScalarMovePair f g e-actualScalarMovePair f g t)+
    (actualScalarMovePair f g e.symm-actualScalarMovePair f g t.symm)-(1-(ρ:ℂ))*actualDegreeOneCompletedPinPair u w j
  rw [hmove,hmove,hmove,hmove,hpin]
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  unfold actualDegreeOneCompletedDirectionPoint actualDegreeOneCompletedMove
  rw [actualPalmReverseTagEquiv]
  change star (g a)*((1-(ρ:ℂ))*(f (e a)-f a)+(f (e.symm a)-f a)-
    (1-(ρ:ℂ))*(actualDegreeOneCompletedPin u j a+actualDegreeOneCompletedPin u (actualPalmReverseTagKind j) a)-
    ((1-(ρ:ℂ))*(f (t a)-f a)+(f (t.symm a)-f a)))=_
  ring

theorem actualDegreeOneTrueUniformDefectPair (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (u w:JointOrbitSeq) (v:GlobalCloudL2)
    (hv:HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t (actualDegreeOneCloudLp u)) v (Ici 0) 0)
    (R:Finset Site) (hR:∀a∉R,w (actualPalmSiteIndex a)=0):
    inner ℂ (actualDegreeOneCloudLp w) (v-actualDegreeOneCloudLp (orbitWeightedSeqCLM u (actualDegreeOneUniformSpatialSymbol ρ p)))=
      ∑i:Fin 4,(p i:ℂ)*actualDegreeOneCompletedDirectionResidual ρ u w (actualNearestTagKind i):=by
  rw [actualDegreeOneCloudInnerSingleton,tsum_eq_sum (s:=R) (fun a ha=>by dsimp only;rw [hR a ha,star_zero,zero_mul])]
  have he (a:Site):
      (v-actualDegreeOneCloudLp (orbitWeightedSeqCLM u (actualDegreeOneUniformSpatialSymbol ρ p))) {a}=
        ∑i:Fin 4,(p i:ℂ)*actualDegreeOneCompletedDirectionPoint ρ u (actualNearestTagKind i) a:=by
    rw [lp.coeFn_sub,Pi.sub_apply]
    change v {a}-actualDegreeOneCloudCoeff (orbitWeightedSeqCLM u (actualDegreeOneUniformSpatialSymbol ρ p)) {a}=_
    rw [actualPalmConstructedGeneratorRowExact ρ hρ hρ1 p hp hpos _ v hv,actualDegreeOneCloudCoeff_singleton,
      actualDegreeOneUniformSpatialOperatorExact]
    unfold actualPalmGlobalGeneratorRow
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    change (p i:ℂ)*(actualPalmGlobalBulkRow ρ (actualPalmDirection (actualNearestTagKind i)) (actualDegreeOneCloudCoeff u) {a}+
      actualPalmTaggedMarkOperator ρ (actualNearestTagKind i) (actualDegreeOneCloudCoeff u) {a})-_ =_
    rw [actualDegreeOneCompletedSingletonOperator ρ hρ.le hρ1.le u (actualNearestTagKind i) a]
    unfold actualDegreeOneCompletedDirectionPoint
    ring
  simp_rw [he,Finset.mul_sum,mul_left_comm (star (w _))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.mul_sum,actualDegreeOneCompletedDirectionPointPair ρ u w _ R hR]

#print axioms actualDegreeOneCloudInnerExact
#print axioms actualDegreeOneCompletedDirectionPointPair
#print axioms actualDegreeOneTrueUniformDefectPair
end
end ASEPTwoPin
