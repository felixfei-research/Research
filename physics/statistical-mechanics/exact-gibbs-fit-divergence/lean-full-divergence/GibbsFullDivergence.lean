import GibbsSchedule
open scoped BigOperators ENNReal
open Set Filter MeasureTheory Function ProbabilityTheory
namespace GibbsFit.Binary

noncomputable def fitScheduleInput (M : ℕ→ℝ) (hM : ∀ n,1≤M n)
    (e : ℝ) (he0 : 0<e) (he1 : e<1/2) : ℕ→ActualFitInput e
  | 0 => initialActualFitInput e he0
  | n+1 => nextActualFitInput he1 (fitScheduleInput M hM e he0 he1 n) (M n) (hM n)

noncomputable def pairCoeffEval (j : ℕ) : PairCoeffs →L[ℝ] ℝ :=
  (show PairCoeffs →ₗ[ℝ] ℝ from
    { toFun := fun a=>a j
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }).mkContinuous 1 (fun a=>by
        change ‖a j‖≤1*‖a‖
        rw [one_mul]
        exact lp.norm_apply_le_norm (by simp) a j)
theorem pairCoeffEval_apply (j : ℕ) (a : PairCoeffs) : pairCoeffEval j a=a j := rfl

theorem pairCoeffSeries_zero_self (r : ℕ→ℕ) (room : ℕ→ℝ) (hpos : ∀ n,0<room n)
    (hdec : ∀ n,room (n+1)≤room n/4) (hr : ∀ n,0<r n) :
    pairCoeffSeries r (fun j=>room j/4) 0=0 := by
  let t j := room j/4
  have hpos' (j : ℕ) : 0<t j := div_pos (hpos j) (by norm_num)
  have ht : Summable t := (material_budget_tail hpos hdec).1
  have hSn : Summable (fun j=>‖singlePairCoeff (r j) (t j)‖) := by
    simpa only [singlePairCoeff_norm,fun j=>abs_of_pos (hpos' j)] using ht
  change pairCoeffEval 0 (pairCoeffSeries r t)=0
  unfold pairCoeffSeries
  rw [(pairCoeffEval 0).map_tsum hSn.of_norm]
  simp_rw [pairCoeffEval_apply,singlePairCoeff_eval]
  have hz (j : ℕ) : (if (0:ℕ)=r j then t j else 0)=0 :=
    if_neg (Nat.ne_of_lt (hr j))
  simp [hz]

theorem actual_all_stage_gibbs_pair_divergence (M : ℕ→ℝ) (hM : ∀ n,1≤M n) (ε : ℝ) (hε : 0<ε) :
    ∃ (a : PairCoeffs) (_ : a 0=0) (ν : Measure Configuration) (_ : IsProbabilityMeasure ν)
      (hν : MeasurePreserving shift ν ν) (m : ℕ→ℕ) (V : ℕ→Submodule ℝ CanonicalB1),
      ‖canonicalPairInteraction a‖<ε ∧ HasPairDLR a ν ∧
      (∀ (μ : Measure Configuration) (_ : IsProbabilityMeasure μ), HasPairDLR a μ → μ=ν) ∧
      StrictMono V ∧ Dense (⋃ n, (V n : Set CanonicalB1)) ∧
      (∀ n, FiniteDimensional ℝ (V n) ∧ V n≤canonicalRangeSpace (m n)) ∧
      ∀ n,
        (∃ x : V n, ∀ y : V n, canonicalFitObj (m n) ν hν x.val ≤ canonicalFitObj (m n) ν hν y.val) ∧
        ∀ x : V n, (∀ y : V n,canonicalFitObj (m n) ν hν x.val≤canonicalFitObj (m n) ν hν y.val) →
          M n<canonicalQuotient (x.val-canonicalPairInteraction a) := by
  classical
  let e := min (ε/4) (1/8)
  have he0 : 0<e := lt_min (by positivity) (by norm_num)
  have he1 : e<1/2 := (min_le_right _ _).trans_lt (by norm_num)
  let I := fitScheduleInput M hM e he0 he1
  let r n := (I n).range+1
  let room n := (I n).room
  let t n := room n/4
  let S (n : ℕ) := inputStage he1 (I n) (M n) (hM n)
  let a := pairCoeffSeries r t
  have hpos (n : ℕ) : 0<room n := (I n).room_pos
  have hdec (n : ℕ) : room (n+1)≤room n/4 :=
    min_le_left _ _
  have hroom (n : ℕ) : room (n+1)≤(S n).budget/2 := min_le_right _ _
  have hr (n : ℕ) : 0<r n := Nat.succ_pos _
  have ha0 : a 0=0 := pairCoeffSeries_zero_self r room hpos hdec hr
  have hpart (n : ℕ) : (I n).coeff=pairCoeffPartial r t n := by
    induction n with
    | zero => simp [I,fitScheduleInput,initialActualFitInput,pairCoeffPartial]
    | succ n ih =>
      change (I n).coeff+singlePairCoeff (r n) (t n)=_
      rw [ih]
      unfold pairCoeffPartial
      rw [Finset.sum_range_succ]
  have htail (n : ℕ) : ‖a-(I n).coeff‖≤room n/3 := by
    rw [hpart n]
    exact pairCoeffSeries_tail_l1 r room hpos hdec n
  have haBound : ‖a‖≤e/3 := by
    simpa [I,room,fitScheduleInput,initialActualFitInput] using htail 0
  have haSmall : 2*(∑' j,|a j|)<1 := by
    rw [← pairCoeffs_norm_eq a]
    have hn : e≤1/8 := min_le_right _ _
    linarith
  let F : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨ν,hProb,hν,hDLR,hunique⟩ := actual_stationary_summable_pair_DLR_exists_unique F
    (Ultrafilter.of_le _) a ha0 (pairCoeffs_summable_abs a) haSmall
  letI := hProb
  let m n := (S n).width
  let V n := (S n).space
  have hInc (n : ℕ) : V n < V (n+1) := by
    have hprev : V n≤canonicalRangeSpace (m n) := (S n).support
    have hnext : canonicalRangeSpace (m n+1)≤V (n+1) := (S (n+1)).contains
    exact (hprev.trans_lt (canonicalRangeSpace_lt_succ _)).trans_le hnext
  have hR (n : ℕ) : n≤(I n).range := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n hn =>
      have hm : (I n).range<(S n).width := (S n).bigger
      change n+1≤(S n).width+1
      omega
  have hDense : Dense (⋃ n, (V n : Set CanonicalB1)) := by
    apply canonicalRange_b1_dense.mono
    intro D hD
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hD
    exact Set.mem_iUnion.mpr ⟨n,(S n).contains (canonicalRangeSpace_mono (hR n) hn)⟩
  have hΦ : ‖canonicalPairInteraction a‖<ε := by
    have hh := canonicalPairInteraction_norm a
    have hlim : e≤ε/4 := min_le_left _ _
    linarith
  refine ⟨a,ha0,ν,hProb,hν,m,V,hΦ,hDLR,hunique,
    strictMono_nat_of_lt_succ hInc,hDense,fun n=>⟨(S n).finite,(S n).support⟩,?_⟩
  intro n
  have hN : (I (n+1)).coeff=(I n).coeff+singlePairCoeff (r n) (t n) := rfl
  have hbudget : ‖(I n).coeff+singlePairCoeff ((I n).range+1) ((I n).room/4)-a‖ < (S n).budget := by
    change ‖(I n).coeff+singlePairCoeff (r n) (t n)-a‖<_
    rw [← hN,norm_sub_rev]
    have hh := htail (n+1)
    have hr := hroom n
    have hB := (S n).budget_pos
    linarith
  exact (S n).fits a ha0 ν hν hDLR hbudget
#print axioms actual_all_stage_gibbs_pair_divergence
end GibbsFit.Binary

