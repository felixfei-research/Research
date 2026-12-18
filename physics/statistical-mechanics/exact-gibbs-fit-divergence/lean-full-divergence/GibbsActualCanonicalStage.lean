import GibbsCanonStage
open scoped BigOperators ENNReal
open Set Filter MeasureTheory Function ProbabilityTheory
namespace GibbsFit.Binary

def restrictPairCoeff (a : PairCoeffs) (k : ℕ) : Fin (k+1)→ℝ := fun r=>a r.val

theorem coeffExtend_restrictPairCoeff (a : PairCoeffs) {k : ℕ}
    (hs : ∀ j, k<j → a j=0) :
    coeffExtend (restrictPairCoeff a k) = a := by
  funext j
  by_cases h : j<k+1
  · simp [coeffExtend,restrictPairCoeff,h]
  · simp [coeffExtend,h,hs j (by omega)]

theorem singlePairCoeff_eval (r : ℕ) (t : ℝ) (j : ℕ) :
    singlePairCoeff r t j = if j=r then t else 0 := by
  unfold singlePairCoeff
  simp [lp.single_apply,Pi.single_apply]

theorem freshPairCoeff_supp (a : PairCoeffs) (R : ℕ) (t : ℝ)
    (hs : ∀ j, R<j → a j=0) :
    ∀ j, R+1<j → (a+singlePairCoeff (R+1) t) j=0 := by
  intro j hj
  change a j+singlePairCoeff (R+1) t j=0
  simp [singlePairCoeff_eval,hs j (by omega : R<j),show j≠R+1 by omega]

noncomputable def canonicalFitObj (m : ℕ) (ν : Measure Configuration) [IsProbabilityMeasure ν]
    (hν : MeasurePreserving shift ν ν) (D : CanonicalB1) : ℝ :=
  exactBinaryObjective (cylinderMass (k:=m) ν) (cylinderMass_is_flow ν hν) (canonicalFiniteEval m D)

theorem actual_canonical_stage_extension (R : ℕ) (a : PairCoeffs) (ha0 : a 0=0)
    (hs : ∀ j, R<j → a j=0) (t M : ℝ) (ht : 0<t) (hM : 1≤M)
    (hsmall : 2*‖a+singlePairCoeff (R+1) t‖<1) :
    ∃ (m : ℕ) (V : Submodule ℝ CanonicalB1) (budget : ℝ),
      R<m ∧ FiniteDimensional ℝ V ∧ canonicalRangeSpace R≤V ∧ V≤canonicalRangeSpace m ∧ 0<budget ∧
      ∀ (c : PairCoeffs) (hc0 : c 0=0) (ν : Measure Configuration) [IsProbabilityMeasure ν]
        (hν : MeasurePreserving shift ν ν) (hDLR : HasPairDLR c ν),
      ‖a+singlePairCoeff (R+1) t-c‖<budget →
      (∃ x : V, ∀ y : V, canonicalFitObj m ν hν x.val ≤ canonicalFitObj m ν hν y.val) ∧
      ∀ x : V, (∀ y : V,canonicalFitObj m ν hν x.val≤canonicalFitObj m ν hν y.val) →
        M<canonicalQuotient (x.val-canonicalPairInteraction c) := by
  classical
  let k := R+1
  let r : Fin (k+1) := baseFreshBond R
  have hr : 0<r.val := Nat.succ_pos R
  have hRr : R<r.val := Nat.lt_succ_self R
  have hRk : R≤k := by omega
  let p := restrictPairCoeff a k
  let f := finitePairPotential p
  let W := (⊤ : Submodule ℝ (Block R→ℝ)).map (liftBlockLM hRk)
  have hP0 : p 0=0 := ha0
  have hW (x : W) : ShortBlock R x.val := by
    obtain ⟨g,_,hg⟩ := Submodule.mem_map.mp x.property
    rw [← hg]
    exact liftBlock_short hRk g
  have hA : f ∈ W := by
    refine Submodule.mem_map.mpr ⟨finitePairPotential (restrictPairCoeff a R),Submodule.mem_top,?_⟩
    have he : coeffExtend (restrictPairCoeff a R)=a := coeffExtend_restrictPairCoeff a hs
    change liftBlock hRk (finitePairPotential (restrictPairCoeff a R)) = _
    rw [lift_finitePairPotential _ k hRk,he]
    rfl
  let anew : Fin (k+1)→ℝ := fun v=>p v+(if v=r then t else 0)
  let afinal := a+singlePairCoeff (R+1) t
  have haNew : anew = restrictPairCoeff afinal k := by
    funext v
    change a v.val + (if v=r then t else 0)=a v.val+singlePairCoeff (R+1) t v.val
    rw [singlePairCoeff_eval]
    by_cases hv : v=r
    · subst v
      simp [r,baseFreshBond]
    · have hv' : v.val≠R+1 := fun he=>hv (Fin.ext he)
      simp [hv,hv']
  have hcoeff : coeffExtend anew = afinal := by
    rw [haNew]
    exact coeffExtend_restrictPairCoeff afinal (freshPairCoeff_supp a R t hs)
  have hθ : 2*(∑' j,|coeffExtend anew j|)<1 := by
    rw [hcoeff,← pairCoeffs_norm_eq]
    exact hsmall
  obtain ⟨d,B,hB,hfit⟩ := actual_pair_stage_correctness_with_l1_tail_budget p hP0 r hr R hRr W hA hW t M ht
    (lt_of_lt_of_le zero_lt_one hM) hθ
  let m := k+d
  have hkm : k≤m := by omega
  have hRm : R≤m := hRk.trans hkm
  let L := liftBlockLM hkm
  let b := Fin.castLE (Nat.succ_le_succ hkm) r
  let X : Block m→ℝ := bond b+(16*M/t) • wholeWordPenalty
  let V := canonicalStageSpace R m X
  let Y := W.map L ⊔ Submodule.span ℝ {X}
  have hmap : V.map (canonicalFiniteEval m)=Y := by
    rw [canonicalStageSpace_image hRm]
    unfold Y W L
    rw [← Submodule.map_comp,liftBlockLM_comp_exact]
  have htailCoeff : coeffExtend (restrictPairCoeff afinal m)=afinal :=
    coeffExtend_restrictPairCoeff afinal (fun j hj => freshPairCoeff_supp a R t hs j (by omega))
  have hbas : L f+t • bond b=finitePairPotential (restrictPairCoeff afinal m) := by
    calc
      _ = liftBlock hkm (f+t • bond r) := by rw [liftBlock_add,liftBlock_smul,liftBlock_bond]; rfl
      _ = liftBlock hkm (finitePairPotential anew) := by rw [finitePairPotential_add_bond]
      _ = _ := by rw [lift_finitePairPotential anew m hkm,hcoeff]; rfl
  let δ := min B (1/4)
  have hδ : 0<δ := lt_min hB (by norm_num)
  refine ⟨m,V,δ,by omega,canonicalStageSpace_finite R m X,le_sup_left,canonicalStageSpace_contained hRm X,hδ,?_⟩
  intro c hc0 ν _ hν hDLR htail
  have hab : (∑' j,|coeffExtend anew j-c j|)<B := by
    rw [hcoeff]
    change (∑' j, |(afinal-c) j|)<B
    rw [← pairCoeffs_norm_eq]
    exact htail.trans_le (min_le_left _ _)
  have hnear := hfit c hc0 (pairCoeffs_summable_abs c) ν hν hDLR hab
  change (∃ x : Y, ∀ y : Y,
      exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν) x.val ≤
        exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν) y.val) ∧
    (∀ x : Y,(∀ y : Y,exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν) x.val ≤
        exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν) y.val) →
      2*M<quotientNorm (blockInteraction (x.val-(L f+t • bond b)))) at hnear
  obtain ⟨⟨x,hx⟩,hall⟩ := hnear
  have hy (z : V) : canonicalFiniteEval m z.val ∈ Y := by
    rw [← hmap]
    exact Submodule.mem_map.mpr ⟨z.val,z.property,rfl⟩
  have hinv (y : Y) : ∃ z : V, canonicalFiniteEval m z.val=y.val := by
    have hh : y.val ∈ V.map (canonicalFiniteEval m) := hmap.symm ▸ y.property
    obtain ⟨z,hz,hzz⟩ := Submodule.mem_map.mp hh
    exact ⟨⟨z,hz⟩,hzz⟩
  obtain ⟨z,hz⟩ := hinv x
  refine ⟨⟨z,fun y=>?_⟩,?_⟩
  · unfold canonicalFitObj
    rw [hz]
    exact hx ⟨canonicalFiniteEval m y.val,hy y⟩
  · intro z hz
    have hZ := hall ⟨canonicalFiniteEval m z.val,hy z⟩ (fun w=>by
      obtain ⟨v,hv⟩ := hinv w
      have hh := hz v
      unfold canonicalFitObj at hh
      rwa [hv] at hh)
    change 2*M<quotientNorm (blockInteraction (canonicalFiniteEval m z.val-(L f+t • bond b))) at hZ
    rw [hbas] at hZ
    have ht' : (∑' j,|c j-coeffExtend (restrictPairCoeff afinal m) j|)<1/4 := by
      rw [htailCoeff]
      simp_rw [abs_sub_comm (c _) (afinal _)]
      change (∑' j, |(afinal-c) j|)<1/4
      rw [← pairCoeffs_norm_eq]
      exact htail.trans_le (min_le_right _ _)
    have hh := exact_pair_residual_tail_transfer (restrictPairCoeff afinal m) c (pairCoeffs_summable_abs c)
      (canonicalFiniteEval m z.val) M hM ht' hZ
    rw [quotientNorm_of_equivalence _ _ (canonical_fit_full_pair_residual_equiv z.val
      (canonicalStageSpace_contained hRm X z.property) c hc0)] at hh
    exact hh.trans_le (absQuotient_le_canonical _)
#print axioms actual_canonical_stage_extension
end GibbsFit.Binary

