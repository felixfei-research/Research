import GibbsActualCanonicalStage
open scoped BigOperators ENNReal
open Set Filter MeasureTheory Function ProbabilityTheory
namespace GibbsFit.Binary

theorem canonicalRangeSpace_lt_succ (R : ℕ) : canonicalRangeSpace R < canonicalRangeSpace (R+1) := by
  classical
  apply lt_of_le_of_ne (canonicalRangeSpace_mono (Nat.le_succ R))
  intro heq
  let x : CanonicalB1 := lp.single (1:ℝ≥0∞) ({R}:Finset ℕ) (fun _=>1)
  have hR : ({R}:Finset ℕ) ∉ canonicalRangeSupports R := by simp [canonicalRangeSupports]
  have hS : ({R}:Finset ℕ) ∈ canonicalRangeSupports (R+1) := by simp [canonicalRangeSupports]
  have hx : x∈canonicalRangeSpace (R+1) := by
    apply (canonicalRangeSpace_iff _ _).mpr
    intro j hj
    exact lp.single_apply_ne _ _ _ (fun he=>hj (he.symm ▸ hS))
  rw [← heq] at hx
  have h0 := (canonicalRangeSpace_iff R x).mp hx ({R}:Finset ℕ) hR
  unfold x at h0
  rw [lp.single_apply_self] at h0
  have h1 := congrFun h0 (fun _=>false)
  norm_num at h1

structure ActualFitStage (R : ℕ) (a : PairCoeffs) (t M : ℝ) where
  width : ℕ
  space : Submodule ℝ CanonicalB1
  budget : ℝ
  bigger : R<width
  finite : FiniteDimensional ℝ space
  contains : canonicalRangeSpace R≤space
  support : space≤canonicalRangeSpace width
  budget_pos : 0<budget
  fits :
    ∀ (c : PairCoeffs) (hc0 : c 0=0) (ν : Measure Configuration) [IsProbabilityMeasure ν]
        (hν : MeasurePreserving shift ν ν) (hDLR : HasPairDLR c ν),
      ‖a+singlePairCoeff (R+1) t-c‖<budget →
      (∃ x : space, ∀ y : space, canonicalFitObj width ν hν x.val ≤ canonicalFitObj width ν hν y.val) ∧
      ∀ x : space, (∀ y : space,canonicalFitObj width ν hν x.val≤canonicalFitObj width ν hν y.val) →
        M<canonicalQuotient (x.val-canonicalPairInteraction c)

noncomputable def chooseActualFitStage (R : ℕ) (a : PairCoeffs) (ha0 : a 0=0)
    (hs : ∀ j, R<j → a j=0) (t M : ℝ) (ht : 0<t) (hM : 1≤M)
    (hsmall : 2*‖a+singlePairCoeff (R+1) t‖<1) : ActualFitStage R a t M :=
  Classical.choice (by
    obtain ⟨m,V,δ,hm,hf,hs₁,hs₂,hδ,hh⟩ := actual_canonical_stage_extension R a ha0 hs t M ht hM hsmall
    exact ⟨⟨m,V,δ,hm,hf,hs₁,hs₂,hδ,hh⟩⟩)

structure ActualFitInput (e : ℝ) where
  range : ℕ
  coeff : PairCoeffs
  room : ℝ
  room_pos : 0<room
  norm_budget : ‖coeff‖+room≤e
  zero : coeff 0=0
  support : ∀ j, range<j → coeff j=0

def initialActualFitInput (e : ℝ) (he : 0<e) : ActualFitInput e where
  range := 0
  coeff := 0
  room := e
  room_pos := he
  norm_budget := by simp
  zero := rfl
  support := fun _ _=>rfl

theorem actualFitInput_small {e : ℝ} (he : e<1/2) (S : ActualFitInput e) :
    2*‖S.coeff+singlePairCoeff (S.range+1) (S.room/4)‖<1 := by
  have hh := norm_add_le S.coeff (singlePairCoeff (S.range+1) (S.room/4))
  rw [singlePairCoeff_norm,abs_of_pos (div_pos S.room_pos (by norm_num))] at hh
  linarith [S.norm_budget,S.room_pos]

noncomputable def inputStage {e : ℝ} (he : e<1/2) (S : ActualFitInput e) (M : ℝ)
    (hM : 1≤M) : ActualFitStage S.range S.coeff (S.room/4) M :=
  chooseActualFitStage S.range S.coeff S.zero S.support (S.room/4) M
    (div_pos S.room_pos (by norm_num)) hM (actualFitInput_small he S)

noncomputable def nextActualFitInput {e : ℝ} (he : e<1/2) (S : ActualFitInput e) (M : ℝ)
    (hM : 1≤M) : ActualFitInput e where
  range := (inputStage he S M hM).width+1
  coeff := S.coeff+singlePairCoeff (S.range+1) (S.room/4)
  room := min (S.room/4) ((inputStage he S M hM).budget/2)
  room_pos := lt_min (div_pos S.room_pos (by norm_num))
    (div_pos (inputStage he S M hM).budget_pos (by norm_num))
  norm_budget := by
    have h := norm_add_le S.coeff (singlePairCoeff (S.range+1) (S.room/4))
    rw [singlePairCoeff_norm,abs_of_pos (div_pos S.room_pos (by norm_num))] at h
    have hh := min_le_left (S.room/4) ((inputStage he S M hM).budget/2)
    linarith [S.norm_budget,S.room_pos]
  zero := by
    change S.coeff 0+singlePairCoeff (S.range+1) (S.room/4) 0=0
    simp [S.zero,singlePairCoeff_eval,show (0:ℕ)≠S.range+1 by omega]
  support := by
    intro j hj
    exact freshPairCoeff_supp S.coeff S.range (S.room/4) S.support j (by
      have h := (inputStage he S M hM).bigger
      omega)
#print axioms chooseActualFitStage
end GibbsFit.Binary

