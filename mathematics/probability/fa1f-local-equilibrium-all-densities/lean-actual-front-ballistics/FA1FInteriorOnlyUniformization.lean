import FA1FInteriorOnlyTaylor
open scoped BigOperators Topology
noncomputable section
namespace FA1FFront

def interiorAction {N : ℕ} (a : FrontAction N) (u : FiniteState N) : FiniteState N :=
  match a.1 with
  | none => u
  | some i => applyAction (some i,a.2) u

def interiorStep (N : ℕ) (q : ℝ) (f : FiniteState N→ℝ) (u : FiniteState N) : ℝ :=
  ∑ a, actionLaw N q a * f (interiorAction a u)

lemma interiorStep_nonneg (N : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) (f : FiniteState N→ℝ)
    (hf : ∀ u, 0≤f u) (u : FiniteState N) : 0 ≤ interiorStep N q f u :=
  Finset.sum_nonneg fun a _=>mul_nonneg (actionLaw_nonneg N hq hQ a) (hf _)

lemma interiorStep_one (N : ℕ) (q : ℝ) (u : FiniteState N) : interiorStep N q (fun _=>1) u=1 := by
  unfold interiorStep
  simp only [mul_one,actionLaw_sum]

lemma interiorMatrixGenerator_uniformize (N : ℕ) (q : ℝ) (f : FiniteState N→ℝ) (u : FiniteState N) :
    interiorMatrixGenerator N q f u = (N+1:ℝ)*(interiorStep N q f u-f u) := by
  let x := extendState N u
  let h := f ∘ restrictState N
  have hu : h x = f u := congrArg f (restrict_extend N u)
  have E : (N+1:ℝ)*(interiorStep N q f u-f u) =
      ∑ a : FrontAction N,proposalWeight q a.2*(f (interiorAction a u)-f u) := by
    unfold interiorStep
    rw [mul_sub,Finset.mul_sum]
    have H1 (a : FrontAction N) : (N+1:ℝ)*(actionLaw N q a*f (interiorAction a u)) =
        proposalWeight q a.2*f (interiorAction a u) := by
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
  unfold interiorMatrixGenerator interiorGenerator
  change _ = _
  simp only [Fintype.sum_bool,proposalWeight,interiorAction,applyAction,sub_self,mul_zero,add_zero,zero_add]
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
  exact J.symm

end FA1FFront
