import FA1FRemoteConditional
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace FA1FFront

private lemma pairFlow_square {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (a-b)^2/(a+b) ≤ flowEntropy a b := by
  have one {x y : ℝ} (hx : 0<x) (hy : 0<y) (hle : y≤x) :
      (x-y)^2/(x+y) ≤ (x-y)*Real.log (x/y) := by
    have H := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
    rw [show 1-(x/y)⁻¹=(x-y)/x by field_simp] at H
    calc
      _ ≤ (x-y)^2/x := div_le_div_of_nonneg_left (sq_nonneg _) hx (by linarith)
      _ = (x-y)*((x-y)/x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hle)
  by_cases h : b≤a
  · exact one ha hb h
  have H := one hb ha (le_of_not_ge h)
  rw [show (b-a)^2/(b+a)=(a-b)^2/(a+b) by ring,Real.log_div hb.ne' ha.ne'] at H
  unfold flowEntropy
  rw [Real.log_div ha.ne' hb.ne']
  convert H using 1
  ring

lemma prefixReference_le_one {l : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1) (u : FiniteState l) :
    prefixReference q u ≤ 1 := by
  have H : (∑ v : FiniteState l, prefixReference q v) = 1 := blockProductNorm_eq q
  rw [← H]
  exact Finset.single_le_sum (fun v _=>(prefixReference_pos hq hQ v).le) (Finset.mem_univ u)

lemma prefixLaw_append_le {j l : ℕ} (ρ : Measure State) [IsProbabilityMeasure ρ]
    (a : FiniteState j) (u : FiniteState l) :
    prefixLaw ρ (Fin.append a u) ≤ prefixLaw ρ a := by
  rw [← prefixLaw_sum_append (l:=l) ρ a]
  exact Finset.single_le_sum (f:=fun b => prefixLaw ρ (Fin.append a b))
    (fun _ _=>ENNReal.toReal_nonneg) (Finset.mem_univ u)

lemma prefixLaw_pair_append_le {j l : ℕ} (ρ : Measure State) [IsProbabilityMeasure ρ]
    (a : FiniteState j) (u v : FiniteState l) (h : u≠v) :
    prefixLaw ρ (Fin.append a u)+prefixLaw ρ (Fin.append a v) ≤ prefixLaw ρ a := by
  classical
  rw [← prefixLaw_sum_append (l:=l) ρ a]
  rw [← Finset.sum_pair (f:=fun b => prefixLaw ρ (Fin.append a b)) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => ENNReal.toReal_nonneg)

/-- Conditional edge discrepancy measured with its genuine conditioning mass
is bounded by the two actual finer-prefix entropy flows. No independence at
the front or at the unread far bit is assumed. -/
theorem remoteConditional_pair_flow_le {j l : ℕ} (i : Fin (l+1)) (a : FiniteState j)
    (u : FiniteState l) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    prefixLaw ρ a *
      (remoteConditional ρ a (setBit i false u)*prefixReference q (setBit i true u) -
       remoteConditional ρ a (setBit i true u)*prefixReference q (setBit i false u))^2 ≤
      ∑ r : Bool,
        flowEntropy (q*prefixLaw ρ (Fin.snoc (Fin.append a (setBit i false u)) r))
          ((1-q)*prefixLaw ρ (Fin.snoc (Fin.append a (setBit i true u)) r)) := by
  let M := prefixLaw ρ a
  let f := setBit i false u
  let t := setBit i true u
  let F := prefixLaw ρ (Fin.append a f)
  let T := prefixLaw ρ (Fin.append a t)
  let A := q*F
  let B := (1-q)*T
  let μ := prefixReference q u
  have hM : 0<M := prefixLaw_pos _ hq hQ ρ hρ _
  have hA : 0<A := mul_pos hq (prefixLaw_pos _ hq hQ ρ hρ _)
  have hB : 0<B := mul_pos (sub_pos.mpr hQ) (prefixLaw_pos _ hq hQ ρ hρ _)
  have hft : f≠t := by
    intro H
    have E := congrFun H i
    simp [f,t,setBit_apply_same] at E
  have HF : F+T≤M := prefixLaw_pair_append_le ρ a f t hft
  have HFT : A+B≤M := by
    refine le_trans (add_le_add ?_ ?_) HF
    · exact mul_le_of_le_one_left ENNReal.toReal_nonneg hQ.le
    · exact mul_le_of_le_one_left ENNReal.toReal_nonneg (by linarith)
  have Hμ : μ^2≤1 := by
    have hm0 : 0≤μ := (prefixReference_pos hq hQ u).le
    simpa using pow_le_pow_left₀ hm0 (prefixReference_le_one hq hQ u) 2
  have E : M *
      (remoteConditional ρ a f*prefixReference q t -
       remoteConditional ρ a t*prefixReference q f)^2 = ((A-B)^2/M)*μ^2 := by
    dsimp [remoteConditional,f,t,F,T,A,B,μ,M]
    rw [law_reference_setBit,law_reference_setBit]
    simp only [proposalWeight,if_true,Bool.false_eq_true,if_false]
    have hn : prefixLaw ρ a ≠ 0 := hM.ne'
    field_simp [hn]
  change M * (remoteConditional ρ a f*prefixReference q t -
       remoteConditional ρ a t*prefixReference q f)^2 ≤ _
  rw [E]
  calc
    _ ≤ (A-B)^2/M := mul_le_of_le_one_right (div_nonneg (sq_nonneg _) hM.le) Hμ
    _ ≤ (A-B)^2/(A+B) := div_le_div_of_nonneg_left (sq_nonneg _) (add_pos hA hB) HFT
    _ ≤ flowEntropy A B := pairFlow_square hA hB
    _ ≤ _ := by
      have HA : A = q*prefixLaw ρ (Fin.snoc (Fin.append a f) true) +
          q*prefixLaw ρ (Fin.snoc (Fin.append a f) false) := by
        dsimp [A,F]
        rw [← prefixLaw_sum_snoc ρ (Fin.append a f),Fintype.sum_bool,mul_add]
      have HB : B = (1-q)*prefixLaw ρ (Fin.snoc (Fin.append a t) true) +
          (1-q)*prefixLaw ρ (Fin.snoc (Fin.append a t) false) := by
        dsimp [B,T]
        rw [← prefixLaw_sum_snoc ρ (Fin.append a t),Fintype.sum_bool,mul_add]
      rw [HA,HB,Fintype.sum_bool]
      exact flowEntropy_merge
        (mul_pos hq (prefixLaw_pos _ hq hQ ρ hρ _))
        (mul_pos hq (prefixLaw_pos _ hq hQ ρ hρ _))
        (mul_pos (sub_pos.mpr hQ) (prefixLaw_pos _ hq hQ ρ hρ _))
        (mul_pos (sub_pos.mpr hQ) (prefixLaw_pos _ hq hQ ρ hρ _))

#print axioms remoteConditional_pair_flow_le
end FA1FFront
