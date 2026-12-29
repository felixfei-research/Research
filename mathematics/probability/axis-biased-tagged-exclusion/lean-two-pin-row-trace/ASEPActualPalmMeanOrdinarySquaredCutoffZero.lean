import ASEPActualPalmCutoffOrdinaryTranslate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualJointSiteShiftSymmNeg (k:Fin 2→ℤ):
    (jointSiteShiftEquiv (-k)).symm=jointSiteShiftEquiv k:=by
  apply Equiv.ext;intro x;rcases x with ⟨x,y⟩
  simp [jointSiteShiftEquiv,horizontalShiftEquiv,verticalShiftEquiv,horizontalShiftSite,verticalShiftSite]

theorem actualFixedCutoffOrdinaryCommute (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (k:Fin 2→ℤ) (g:GlobalCloudL2):
    actualFixedCutoffLp n hn p hp hb (actualCloudPermutationLp (jointSiteShiftEquiv k) g)=
      actualCloudPermutationLp (jointSiteShiftEquiv k) (actualFixedCutoffLp n hn p hp hb g):=by
  apply lp.ext
  have he (u:Finset Site→ℂ):actualDiagonalCloudTranslate k u=actualCloudPermutation (jointSiteShiftEquiv k) u:=by
    funext B;rw [actualDiagonalCloudTranslatePermutation,actualJointSiteShiftSymmNeg]
  have h:=actualPhysicalCutoffTranslate n hn p hp hb k g (by simpa using (lp.memℓp g).summable (by norm_num))
  have hcon (u v:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2) (h:u=v):
      actualPhysicalBoundedMultiplier n hn p hp hb u hu=actualPhysicalBoundedMultiplier n hn p hp hb v hv:=by subst v;rfl
  change actualPhysicalBoundedMultiplier n hn p hp hb (actualCloudPermutation (jointSiteShiftEquiv k) g) _=actualCloudPermutation (jointSiteShiftEquiv k) (actualPhysicalBoundedMultiplier n hn p hp hb g _)
  calc
    _=actualPhysicalBoundedMultiplier n hn p hp hb (actualDiagonalCloudTranslate k g) (actualDiagonalCloudTranslate_l2 k g (by simpa using (lp.memℓp g).summable (by norm_num))):=hcon _ _ _ _ (he g).symm
    _=actualDiagonalCloudTranslate k (actualPhysicalBoundedMultiplier n hn p hp hb g _):=h
    _=_:=he _

theorem actualMeanOrdinarySquaredCutoffZero (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (k:Fin 2→ℤ) (g:GlobalCloudL2):
    (actualOrdinaryTranslationSkewPair (jointSiteShiftEquiv k)
      (actualFixedCutoffLp n hn p hp hb (actualFixedCutoffLp n hn p hp hb g)) g).re=0:=by
  let F:=actualFixedCutoffLp n hn p hp hb
  let e:=jointSiteShiftEquiv k
  have h1:actualCloudPermutationLp e (F (F g))=F (actualCloudPermutationLp e (F g)):=
    (actualFixedCutoffOrdinaryCommute n hn p hp hb k (F g)).symm
  have h2:actualCloudPermutationLp e.symm (F (F g))=F (actualCloudPermutationLp e.symm (F g)):=by
    have he:e.symm=jointSiteShiftEquiv (-k):=by
      change (jointSiteShiftEquiv k).symm=jointSiteShiftEquiv (-k)
      rw [←actualJointSiteShiftSymmNeg k];simp
    rw [he];exact (actualFixedCutoffOrdinaryCommute n hn p hp hb (-k) (F g)).symm
  unfold actualOrdinaryTranslationSkewPair
  change (inner ℂ g (actualCloudPermutationLp e (F (F g))-actualCloudPermutationLp e.symm (F (F g)))).re=0
  rw [inner_sub_right,h1,h2,actualGlobalCloudInnerExact,actualGlobalCloudInnerExact,
    actualPhysicalCutoffSelfAdjoint n hn p hp hb,actualPhysicalCutoffSelfAdjoint n hn p hp hb,
    ←actualGlobalCloudInnerExact,←actualGlobalCloudInnerExact]
  rw [actualCloudPermutationLpAdjoint e]
  have he:=inner_conj_symm (𝕜:=ℂ) (actualCloudPermutationLp e.symm (F g)) (F g)
  change star (inner ℂ (F g) (actualCloudPermutationLp e.symm (F g)))=inner ℂ (actualCloudPermutationLp e.symm (F g)) (F g) at he
  change (inner ℂ (actualCloudPermutationLp e.symm (F g)) (F g)).re-(inner ℂ (F g) (actualCloudPermutationLp e.symm (F g))).re=0
  have hR:=congrArg Complex.re he
  simp only [Complex.star_def,Complex.conj_re] at hR
  linarith

#print axioms actualFixedCutoffOrdinaryCommute
#print axioms actualMeanOrdinarySquaredCutoffZero
end
end ASEPTwoPin
