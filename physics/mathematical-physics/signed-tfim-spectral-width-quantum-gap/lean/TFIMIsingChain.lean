import TFIMCycleScalar
import Mathlib.Data.Fintype.BigOperators

namespace SignedTFIM
open scoped BigOperators

def spinValue (s : Bool) : ℝ := if s then 1 else -1

noncomputable def isingStepWeight (K v : ℝ) (a b : Bool) : ℝ :=
  Real.exp (K*spinValue a*spinValue b+v*spinValue b)

/-- A path partition function with prescribed left spin and an arbitrary positive right weight. -/
noncomputable def isingPathZ (K : ℝ) (R : Bool → ℝ) : List ℝ → Bool → ℝ
  | [], a => R a
  | v::tail, a => ∑ b : Bool, isingStepWeight K v a b * isingPathZ K R tail b

theorem isingPathZ_pos (K : ℝ) (R : Bool → ℝ) (hR : ∀ b, 0 < R b) (v : List ℝ) (a : Bool) :
    0 < isingPathZ K R v a := by
  induction v generalizing a with
  | nil => exact hR a
  | cons v tail ih =>
    rw [isingPathZ,Fintype.sum_bool]
    exact add_pos (mul_pos (Real.exp_pos _) (ih _)) (mul_pos (Real.exp_pos _) (ih _))

/-- The normalized conditional next-spin marginal, integrating the full remaining right tail. -/
noncomputable def isingNextProbability (K v : ℝ) (R : Bool → ℝ) (a : Bool) : ℝ :=
  isingStepWeight K v a true * R true/(isingStepWeight K v a false * R false+
    isingStepWeight K v a true * R true)

theorem isingNextProbability_eq_effectiveField (K v : ℝ) (R : Bool → ℝ)
    (hR : ∀ b, 0 < R b) (a : Bool) :
    isingNextProbability K v R a =
      spinTransitionPlus (v+Real.log (R true/R false)/2) K a := by
  have hRp : 0 < R true/R false := div_pos (hR true) (hR false)
  let x := K*spinValue a+v
  have hx : isingNextProbability K v R a =
      (Real.exp x * R true)/(Real.exp (-x)*R false+Real.exp x*R true) := by
    unfold isingNextProbability isingStepWeight
    simp only [spinValue, if_true,Bool.false_eq_true,if_false,mul_one,mul_neg]
    simp only [x, spinValue, neg_add_rev, add_comm (-v)]
  rw [hx,spinTransitionPlus,tanh_exp_ratio]
  have H : Real.exp (2*(v+Real.log (R true/R false)/2+K*(if a then 1 else -1))) =
      Real.exp (2*x)*(R true/R false) := by
    rw [show 2*(v+Real.log (R true/R false)/2+K*(if a then 1 else -1)) =
      2*x+Real.log (R true/R false) by dsimp [x,spinValue]; ring,
      Real.exp_add,Real.exp_log hRp]
  let P := Real.exp x*R true
  let Q := Real.exp (-x)*R false
  have hP : 0 < P := mul_pos (Real.exp_pos _) (hR _)
  have hQ : 0 < Q := mul_pos (Real.exp_pos _) (hR _)
  have hPQ : Real.exp (2*x)*(R true/R false)=P/Q := by
    rw [show 2*x=x+x by ring,Real.exp_add]
    dsimp [P,Q]
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero x,(hR false).ne']
  rw [H,hPQ]
  change P/(Q+P)=(1+(P/Q-1)/(P/Q+1))/2
  have h1 : 0 < Q+P := add_pos hQ hP
  have h2 : 0 < P/Q+1 := by positivity
  field_simp [hQ.ne',h1.ne',h2.ne']
  ring

noncomputable def isingStepProbability (K v : ℝ) (R : Bool → ℝ) (a b : Bool) : ℝ :=
  isingStepWeight K v a b * R b / (∑ c : Bool, isingStepWeight K v a c * R c)

theorem isingStepProbability_normalized (K v : ℝ) (R : Bool → ℝ)
    (hR : ∀ b, 0 < R b) (a : Bool) :
    (∀ b, 0 ≤ isingStepProbability K v R a b) ∧ (∑ b, isingStepProbability K v R a b)=1 := by
  have h : 0 < ∑ c : Bool, isingStepWeight K v a c * R c := by
    rw [Fintype.sum_bool]
    exact add_pos (mul_pos (Real.exp_pos _) (hR _)) (mul_pos (Real.exp_pos _) (hR _))
  constructor
  · intro b
    exact (div_pos (mul_pos (Real.exp_pos _) (hR _)) h).le
  · unfold isingStepProbability
    simp only [div_eq_mul_inv,← Finset.sum_mul,mul_inv_cancel₀ h.ne']

theorem isingStepProbability_plus_eq (K v : ℝ) (R : Bool → ℝ) (a : Bool) :
    isingStepProbability K v R a true = isingNextProbability K v R a := by
  unfold isingStepProbability isingNextProbability
  rw [Fintype.sum_bool,add_comm]

/-- Actual propagation with backward partition messages. The varying fields are
    generated from the positive tail partition functions, not assumed. -/
noncomputable def isingPathLastPlus (K : ℝ) (R : Bool → ℝ) (v : List ℝ) (p : ℝ) : ℝ :=
  match v with
  | [] => p
  | h::t =>
    let vEff := h+Real.log (isingPathZ K R t true/isingPathZ K R t false)/2
    isingPathLastPlus K R t (binaryStep vEff K p)

theorem isingPathLastPlus_contract (K : ℝ) (hK : 0 ≤ K)
    (R : Bool → ℝ) (v : List ℝ) (p q : ℝ) :
    |isingPathLastPlus K R v p-isingPathLastPlus K R v q| ≤
      (Real.tanh K)^v.length*|p-q| := by
  have hT : 0 ≤ Real.tanh K := (spinTransitionPlus_sharp_arbitrary_field 0 K hK).1.trans
    (spinTransitionPlus_sharp_arbitrary_field 0 K hK).2
  induction v generalizing p q with
  | nil => simp [isingPathLastPlus]
  | cons h t ih =>
    let eff := h+Real.log (isingPathZ K R t true/isingPathZ K R t false)/2
    simp only [isingPathLastPlus,List.length_cons]
    calc
      _ ≤ (Real.tanh K)^t.length * |binaryStep eff K p-binaryStep eff K q| := ih _ _
      _ ≤ (Real.tanh K)^t.length * (Real.tanh K*|p-q|) :=
        mul_le_mul_of_nonneg_left (binaryStep_contract eff K p q hK) (pow_nonneg hT _)
      _ = _ := by rw [pow_succ]; ring


noncomputable def isingPathZLastPlus (K : ℝ) (R : Bool → ℝ) : List ℝ → Bool → ℝ
  | [], a => if a then R a else 0
  | v::tail, a => ∑ b : Bool, isingStepWeight K v a b * isingPathZLastPlus K R tail b

theorem isingPathLastPlus_affine (K : ℝ) (R : Bool → ℝ) (v : List ℝ) (s p q : ℝ) :
    isingPathLastPlus K R v (s*p+(1-s)*q) =
      s*isingPathLastPlus K R v p+(1-s)*isingPathLastPlus K R v q := by
  induction v generalizing p q with
  | nil => rfl
  | cons h t ih =>
    let eff := h+Real.log (isingPathZ K R t true/isingPathZ K R t false)/2
    simp only [isingPathLastPlus]
    have hb : binaryStep eff K (s*p+(1-s)*q) =
      s*binaryStep eff K p+(1-s)*binaryStep eff K q := by unfold binaryStep; ring
    change isingPathLastPlus K R t (binaryStep eff K (s*p+(1-s)*q)) = _
    rw [hb,ih]

theorem isingPath_lastMarginal_exact (K : ℝ) (R : Bool → ℝ) (hR : ∀ b, 0 < R b)
    (v : List ℝ) (a : Bool) :
    isingPathLastPlus K R v (if a then 1 else 0) =
       isingPathZLastPlus K R v a/isingPathZ K R v a := by
  induction v generalizing a with
  | nil => cases a <;> simp [isingPathLastPlus,isingPathZLastPlus,isingPathZ,(hR _).ne']
  | cons h t ih =>
    let R' := isingPathZ K R t
    have hR' (b) : 0 < R' b := isingPathZ_pos K R hR t b
    let eff := h+Real.log (R' true/R' false)/2
    let P := isingStepProbability K h R' a true
    let Q := isingStepProbability K h R' a false
    have hPQ : P+Q=1 := by
      simpa [P,Q,Fintype.sum_bool] using (isingStepProbability_normalized K h R' hR' a).2
    have hP : P = spinTransitionPlus eff K a := by
      dsimp [P,eff]
      rw [isingStepProbability_plus_eq,isingNextProbability_eq_effectiveField _ _ _ hR']
    have hb : binaryStep eff K (if a then 1 else 0)=P := by
      rw [hP]
      cases a <;> simp [binaryStep]
    have hpone : P= P*1+(1-P)*0 := by ring
    rw [isingPathLastPlus]
    change isingPathLastPlus K R t (binaryStep eff K (if a then 1 else 0)) = _
    rw [hb, hpone,isingPathLastPlus_affine]
    have h1 : isingPathLastPlus K R t 1 = isingPathZLastPlus K R t true / R' true := ih true
    have h0 : isingPathLastPlus K R t 0 = isingPathZLastPlus K R t false / R' false := ih false
    rw [h1,h0,show 1-P=Q by linarith,isingPathZLastPlus,isingPathZ,Fintype.sum_bool,Fintype.sum_bool]
    change (isingStepWeight K h a true * R' true / _) * _ + (isingStepWeight K h a false * R' false / _) * _ = _
    have hden : 0 < ∑ c : Bool, isingStepWeight K h a c * R' c := by
      rw [Fintype.sum_bool]
      exact add_pos (mul_pos (Real.exp_pos _) (hR' _)) (mul_pos (Real.exp_pos _) (hR' _))
    have hz : (∑ c : Bool, isingStepWeight K h a c * R' c) =
        isingStepWeight K h a true * R' true+isingStepWeight K h a false * R' false := Fintype.sum_bool _
    rw [← hz]
    field_simp [(hR' true).ne',(hR' false).ne',hden.ne']

theorem isingPath_lastMarginal_leftBoundary_forgetting (K : ℝ) (hK : 0 ≤ K)
    (R : Bool → ℝ) (hR : ∀ b, 0 < R b) (v : List ℝ) :
    |isingPathZLastPlus K R v true/isingPathZ K R v true-
      isingPathZLastPlus K R v false/isingPathZ K R v false| ≤ (Real.tanh K)^v.length := by
  rw [← isingPath_lastMarginal_exact K R hR v true,← isingPath_lastMarginal_exact K R hR v false]
  simpa using isingPathLastPlus_contract K hK R v 1 0


theorem isingPathZ_append (K : ℝ) (R : Bool → ℝ) (u v : List ℝ) (a : Bool) :
    isingPathZ K R (u++v) a = isingPathZ K (isingPathZ K R v) u a := by
  induction u generalizing a with
  | nil => rfl
  | cons h t ih =>
    simp only [List.cons_append,isingPathZ]
    exact Finset.sum_congr rfl (fun b _ => by rw [ih])

noncomputable def isingPathSplitPlus (K : ℝ) (R : Bool → ℝ) (u v : List ℝ) (a : Bool) : ℝ :=
    isingPathZLastPlus K (isingPathZ K R v) u a/isingPathZ K R (u++v) a

theorem isingPath_splitMarginal_leftBoundary_forgetting (K : ℝ) (hK : 0 ≤ K)
    (R : Bool → ℝ) (hR : ∀ b, 0 < R b) (u v : List ℝ) :
    |isingPathSplitPlus K R u v true-isingPathSplitPlus K R u v false| ≤ (Real.tanh K)^u.length := by
  unfold isingPathSplitPlus
  rw [isingPathZ_append,isingPathZ_append]
  exact isingPath_lastMarginal_leftBoundary_forgetting K hK (isingPathZ K R v) (isingPathZ_pos K R hR v) u

#print axioms isingPath_splitMarginal_leftBoundary_forgetting
#print axioms isingPath_lastMarginal_leftBoundary_forgetting
#print axioms isingNextProbability_eq_effectiveField
#print axioms isingPathLastPlus_contract
end SignedTFIM
