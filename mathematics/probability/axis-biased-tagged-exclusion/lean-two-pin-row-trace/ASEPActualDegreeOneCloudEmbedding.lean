import ASEPActualDegreeOneTaggedCorrectorMassLimit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 2000000

def actualDegreeOneCloudEquiv : (Fin 2→ℤ) ≃ {B:Finset Site // B.card=1}:=
  Equiv.ofBijective (fun k=>⟨{(k 0,k 1)},by simp⟩) (by
    constructor
    · intro a b h
      have hAB:(a 0,a 1)=(b 0,b 1):=Finset.singleton_inj.mp (congrArg Subtype.val h)
      funext i
      fin_cases i
      · exact congrArg Prod.fst hAB
      · exact congrArg Prod.snd hAB
    · intro B
      obtain ⟨x,hx⟩:=Finset.card_eq_one.mp B.property
      refine ⟨actualPalmSiteIndex x,Subtype.ext ?_⟩
      rw [hx]
      rfl)

def actualDegreeOneCloudCoeff (u:JointOrbitSeq) (B:Finset Site):ℂ:=
  if h:B.card=1 then u (actualDegreeOneCloudEquiv.symm ⟨B,h⟩) else 0

theorem actualDegreeOneCloudCoeff_singleton (u:JointOrbitSeq) (x:Site):
    actualDegreeOneCloudCoeff u {x}=u (actualPalmSiteIndex x):=by
  unfold actualDegreeOneCloudCoeff
  rw [dif_pos (by simp)]
  apply congrArg (fun k=>u k)
  apply actualDegreeOneCloudEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

theorem actualDegreeOneCloudCoeff_summable (u:JointOrbitSeq):
    Summable (fun B=>‖actualDegreeOneCloudCoeff u B‖^2):=by
  let S:Set (Finset Site):={B|B.card=1}
  let f:Finset Site→ℝ:=fun B=>‖actualDegreeOneCloudCoeff u B‖^2
  have hu:Summable (fun k:Fin 2→ℤ=>‖u k‖^2):=by simpa using (lp.memℓp u).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hs:Summable (fun B:{B:Finset Site // B.card=1}=>‖u (actualDegreeOneCloudEquiv.symm B)‖^2):=
    hu.comp_injective actualDegreeOneCloudEquiv.symm.injective
  have hS:Summable (f ∘ (Subtype.val:S→Finset Site)):=by
    apply (summable_congr (f:=fun B:S=>‖u (actualDegreeOneCloudEquiv.symm B)‖^2) (g:=f ∘ (Subtype.val:S→Finset Site)) ?_).mp hs
    intro B
    have h:B.val.card=1:=B.property
    change ‖u (actualDegreeOneCloudEquiv.symm B)‖^2=‖actualDegreeOneCloudCoeff u B.val‖^2
    simp only [actualDegreeOneCloudCoeff,dif_pos h]
    rfl
  have hI:Summable (S.indicator f):=summable_subtype_iff_indicator.mp hS
  apply (summable_congr (f:=S.indicator f) (g:=f) ?_).mp hI
  intro B
  by_cases h:B.card=1
  · exact Set.indicator_of_mem (show B∈S from h) f
  · rw [Set.indicator_of_notMem (show B∉S from h)]
    change 0=‖actualDegreeOneCloudCoeff u B‖^2
    simp only [actualDegreeOneCloudCoeff,dif_neg h,norm_zero,zero_pow (by decide:2≠0)]

def actualDegreeOneCloudLp (u:JointOrbitSeq):GlobalCloudL2:=
  ⟨actualDegreeOneCloudCoeff u,memℓp_gen (by simpa using actualDegreeOneCloudCoeff_summable u)⟩

theorem actualDegreeOneCloudLp_degree (u:JointOrbitSeq):actualDegreeAtMost 1 (actualDegreeOneCloudLp u):=by
  intro B hB
  change actualDegreeOneCloudCoeff u B=0
  simp [actualDegreeOneCloudCoeff,(show B.card≠1 by omega)]

#print axioms actualDegreeOneCloudCoeff_singleton
#print axioms actualDegreeOneCloudCoeff_summable
#print axioms actualDegreeOneCloudLp_degree
end
end ASEPTwoPin
