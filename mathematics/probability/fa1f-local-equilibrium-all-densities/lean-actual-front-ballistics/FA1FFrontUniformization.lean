import FA1FFrontFinite
import Mathlib.Data.Matrix.Basic
open scoped BigOperators
noncomputable section
namespace FA1FFront

/-- A ring of the chosen rate-one clock, or of the independent unit-rate clock whose
mark chooses front push (q) or pop (1-q). A forbidden pop leaves the state unchanged. -/
abbrev FrontAction (N : ℕ) := Option (Fin N) × Bool

def proposalWeight (q : ℝ) (b : Bool) : ℝ := if b then q else 1-q

def applyAction {N : ℕ} (a : FrontAction N) (u : FiniteState N) : FiniteState N :=
  restrictState N <| match a with
  | (some i,b) => legalRefresh (extendState N u) i.val b
  | (none,true) => push (extendState N u)
  | (none,false) => pop (extendState N u)

def actionLaw (N : ℕ) (q : ℝ) (a : FrontAction N) : ℝ :=
  proposalWeight q a.2/(N+1:ℝ)

lemma actionLaw_nonneg (N : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) (a : FrontAction N) :
    0≤actionLaw N q a := by
  unfold actionLaw proposalWeight
  split
  · exact div_nonneg hq (by positivity)
  · exact div_nonneg (sub_nonneg.mpr hQ) (by positivity)

lemma actionLaw_sum (N : ℕ) (q : ℝ) : ∑ a,actionLaw N q a=1 := by
  rw [Fintype.sum_prod_type]
  have E (i : Option (Fin N)) : (∑ b : Bool,actionLaw N q (i,b))=(N+1:ℝ)⁻¹ := by
    simp [actionLaw,proposalWeight]
    ring
  simp only [E,Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity : (N+1:ℝ)≠0)

def frontStep (N : ℕ) (q : ℝ) (f : FiniteState N→ℝ) (u : FiniteState N) : ℝ :=
  ∑ a, actionLaw N q a * f (applyAction a u)

lemma frontStep_nonneg (N : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) (f : FiniteState N→ℝ)
    (hf : ∀ u, 0≤f u) (u : FiniteState N) : 0≤frontStep N q f u :=
  Finset.sum_nonneg fun a _=>mul_nonneg (actionLaw_nonneg N hq hQ a) (hf _)

lemma frontStep_one (N : ℕ) (q : ℝ) (u : FiniteState N) : frontStep N q (fun _=>1) u=1 := by
  unfold frontStep
  simp only [mul_one,actionLaw_sum]

lemma legalRefresh_disallowed (x : State) (i : ℕ) (b : Bool) (H : legal x i=false) :
    legalRefresh x i b=x := by
  funext j
  simp [legalRefresh,H]

lemma matrixGenerator_uniformize (N : ℕ) (q : ℝ) (f : FiniteState N→ℝ) (u : FiniteState N) :
    matrixGenerator N q f u = (N+1:ℝ)*(frontStep N q f u-f u) := by
  let x := extendState N u
  let h := f ∘ restrictState N
  have hu : h x = f u := congrArg f (restrict_extend N u)
  have E : (N+1:ℝ)*(frontStep N q f u-f u) =
      ∑ a : FrontAction N,proposalWeight q a.2*(f (applyAction a u)-f u) := by
    unfold frontStep
    rw [mul_sub,Finset.mul_sum]
    have H1 (a : FrontAction N) : (N+1:ℝ)*(actionLaw N q a*f (applyAction a u)) =
        proposalWeight q a.2*f (applyAction a u) := by
      unfold actionLaw
      field_simp
    simp_rw [H1,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    congr 1
    rw [Fintype.sum_prod_type]
    have H2 : (∑ b : Bool,proposalWeight q b)=1 := by
      simp [proposalWeight]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
      Nat.cast_one,H2,mul_one]
  rw [E,Fintype.sum_prod_type,Fintype.sum_option]
  unfold matrixGenerator frontGenerator
  change _ = _
  simp only [Fintype.sum_bool,proposalWeight,applyAction]
  have Hg (i : Fin N) :
      q*(h (legalRefresh x i true)-f u)+(1-q)*(h (legalRefresh x i false)-f u) =
      if legal x i then q*(h (legalRefresh x i true)-h x)+(1-q)*(h (legalRefresh x i false)-h x) else 0 := by
    by_cases H : legal x i
    · simp [H,hu]
    · have H' : legal x i=false := Bool.eq_false_of_not_eq_true H
      rw [legalRefresh_disallowed x i true H',legalRefresh_disallowed x i false H']
      simp [H,hu]
  rw [← Fin.sum_univ_eq_sum_range]
  have J : (∑ i : Fin N, (q*(h (legalRefresh x i true)-f u)+(1-q)*(h (legalRefresh x i false)-f u))) =
      ∑ i : Fin N,if legal x i then q*(h (legalRefresh x i true)-h x)+(1-q)*(h (legalRefresh x i false)-h x) else 0 :=
    Finset.sum_congr rfl fun i _=>Hg i
  have Hpop : h (pop x)-h x=if x 0 then h (pop x)-h x else 0 := by
    by_cases H : x 0
    · simp [H]
    · simp [H,pop]
  change (∑ i : Fin N,if legal x i then _ else 0)+q*(h (push x)-h x)+(1-q)*(if x 0 then _ else 0) =
    q*(h (push x)-f u)+(1-q)*(h (pop x)-f u) +
      ∑ i : Fin N, (q*(h (legalRefresh x i true)-f u)+(1-q)*(h (legalRefresh x i false)-f u))
  rw [J, ← hu,← Hpop]
  ring

end FA1FFront
