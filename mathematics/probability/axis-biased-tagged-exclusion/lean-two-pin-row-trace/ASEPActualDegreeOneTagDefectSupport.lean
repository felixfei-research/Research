import ASEPActualDegreeOneTagOrdinaryPinDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeOneTagDefect (j:TaggedShiftKind) (u:JointOrbitSeq) (q:Fin 2→ℤ):ℂ:=
  u (actualPalmSiteIndex ((actualPalmSiteEquiv j).symm (q 0,q 1)))-u (q-actualPalmSiteIndex (actualPalmDirection j))

theorem actualDegreeOneTagDefectOutside (j:TaggedShiftKind) (u:JointOrbitSeq) (q:Fin 2→ℤ)
    (h:q 1∉({-1,0,1}:Finset ℤ)):actualDegreeOneTagDefect j u q=0:=by
  have h1:q 1≠ -1:=fun e=>h (by simp [e])
  have h2:q 1≠0:=fun e=>h (by simp [e])
  have h3:q 1≠1:=fun e=>h (by simp [e])
  have he:actualPalmSiteIndex ((actualPalmSiteEquiv j).symm (q 0,q 1))=q-actualPalmSiteIndex (actualPalmDirection j):=by
    cases j
    · funext i;fin_cases i <;> simp [actualPalmSiteEquiv,horizontalShiftEquiv,horizontalShiftSite,actualPalmSiteIndex,actualPalmSiteAxis,actualPalmDirection,Pi.sub_apply] <;> omega
    · funext i;fin_cases i <;> simp [actualPalmSiteEquiv,horizontalShiftEquiv,horizontalShiftSite,actualPalmSiteIndex,actualPalmSiteAxis,actualPalmDirection,Pi.sub_apply] <;> omega
    · have ho:¬onConveyor (tyInv (q 0,q 1)):=by
        unfold onConveyor tyInv
        simp only [Prod.fst,Prod.snd]
        intro hh
        rcases hh.2 with he|he
        · apply h2;omega
        · apply h3;omega
      have hs:predecessorSite (tyInv (q 0,q 1))=tyInv (q 0,q 1):=by simp [predecessorSite,ho]
      change actualPalmSiteIndex (predecessorSite (tyInv (q 0,q 1)))=_
      rw [hs]
      funext i;fin_cases i <;> simp [tyInv,actualPalmSiteIndex,actualPalmSiteAxis,actualPalmDirection,Pi.sub_apply] <;> omega
    · have ho:¬onConveyor (q 0,q 1):=by simp [onConveyor,h1,h2]
      have hs:successorSite (q 0,q 1)=(q 0,q 1):=by simp [successorSite,ho]
      change actualPalmSiteIndex (ty (successorSite (q 0,q 1)))=_
      rw [hs]
      funext i;fin_cases i <;> simp [ty,actualPalmSiteIndex,actualPalmSiteAxis,actualPalmDirection,Pi.sub_apply] <;> omega
  simp [actualDegreeOneTagDefect,he]

theorem actualDegreeOneTagDefectHorizontal (j:TaggedShiftKind) (u:JointOrbitSeq) (q:Fin 2→ℤ)
    (h:j=TaggedShiftKind.horizontalForward∨j=TaggedShiftKind.horizontalReverse):actualDegreeOneTagDefect j u q=0:=by
  rcases h with rfl|rfl
  · have he:actualPalmSiteIndex ((actualPalmSiteEquiv .horizontalForward).symm (q 0,q 1))=q-actualPalmSiteIndex (actualPalmDirection .horizontalForward):=by
      funext i;fin_cases i <;> simp [actualPalmSiteEquiv,horizontalShiftEquiv,horizontalShiftSite,actualPalmSiteIndex,actualPalmSiteAxis,actualPalmDirection,Pi.sub_apply] <;> omega
    simp [actualDegreeOneTagDefect,he]
  · have he:actualPalmSiteIndex ((actualPalmSiteEquiv .horizontalReverse).symm (q 0,q 1))=q-actualPalmSiteIndex (actualPalmDirection .horizontalReverse):=by
      funext i;fin_cases i <;> simp [actualPalmSiteEquiv,horizontalShiftEquiv,horizontalShiftSite,actualPalmSiteIndex,actualPalmSiteAxis,actualPalmDirection,Pi.sub_apply] <;> omega
    simp [actualDegreeOneTagDefect,he]

theorem actualDegreeOneTagDefectMass (j:TaggedShiftKind) (u:JointOrbitSeq):
    (∑' q:Fin 2→ℤ,ENNReal.ofReal (‖actualDegreeOneTagDefect j u q‖^2))≤
      10*complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u):=by
  let f:=actualDegreeOneCloudCoeff u
  let k:=actualPalmSiteIndex (actualPalmDirection j)
  let F:=fun q:Fin 2→ℤ=>actualPalmTaggedDifference j f {(q 0,q 1)}
  let H:=fun q:Fin 2→ℤ=>u (q-k)-u q
  have hF:∀q,F q=u (actualPalmSiteIndex ((actualPalmSiteEquiv j).symm (q 0,q 1)))-u q:=by
    intro q
    unfold F f
    rw [actualDegreeOneTaggedDifferenceSingleton]
    have h:actualPalmSiteIndex (q 0,q 1)=q:=by funext i;fin_cases i <;> rfl
    rw [h]
  have hpt:∀q,ENNReal.ofReal (‖actualDegreeOneTagDefect j u q‖^2)≤2*(ENNReal.ofReal (‖F q‖^2)+ENNReal.ofReal (‖H q‖^2)):=by
    intro q
    rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
    apply ENNReal.ofReal_le_ofReal
    have h:actualDegreeOneTagDefect j u q=F q-H q:=by rw [hF];unfold H actualDegreeOneTagDefect k;ring
    rw [h]
    have ht:‖F q-H q‖≤‖F q‖+‖H q‖:=norm_sub_le _ _
    have hs:‖F q-H q‖^2≤(‖F q‖+‖H q‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ht
    nlinarith [sq_nonneg (‖F q‖-‖H q‖)]
  apply (ENNReal.tsum_le_tsum hpt).trans
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_add]
  have hFm:(∑' q:Fin 2→ℤ,ENNReal.ofReal (‖F q‖^2))≤homogeneousSqMass 1 (actualPalmTaggedDifference j f):=by
    unfold homogeneousSqMass
    apply (ENNReal.tsum_le_tsum (fun q=>le_of_eq (by change ENNReal.ofReal (‖F q‖^2)=(if (({(q 0,q 1)}:Finset Site).card=1) then ENNReal.ofReal (‖actualPalmTaggedDifference j f {(q 0,q 1)}‖^2) else 0);simp [F]))).trans
    have hi:Function.Injective (fun q:Fin 2→ℤ=>({(q 0,q 1)}:Finset Site)):=by
      intro a b e
      have hh:=Finset.singleton_inj.mp e
      funext i
      fin_cases i
      · exact congrArg Prod.fst hh
      · exact congrArg Prod.snd hh
    exact ENNReal.tsum_comp_le_tsum_of_injective hi _
  have hHm:(∑' q:Fin 2→ℤ,ENNReal.ofReal (‖H q‖^2))≤complexExchangeEnergy 1 f:=by
    change actualDegreeOneAxisCost u k≤_
    rw [actualDegreeOneAxisLIntegral,actualDegreeOneReferenceFourierExact]
    have hK (z:UnitTorus2):‖mFourier k z-1‖^2≤scalarTorusSymbol z:=by simpa [actualDegreeOneDirectionMultiplier,k] using actualDegreeOneDirectionMultiplierBound j z
    apply (lintegral_mono (fun z=>ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hK z) (sq_nonneg _)))).trans
    exact le_mul_of_one_le_left' (by norm_num)
  apply (mul_le_mul_left' (add_le_add (hFm.trans (actualPalmTaggedDifferenceEnergy j 1 f)) hHm) 2).trans_eq
  norm_num
  ring

#print axioms actualDegreeOneTagDefectOutside
#print axioms actualDegreeOneTagDefectHorizontal
#print axioms actualDegreeOneTagDefectMass
end
end ASEPTwoPin
