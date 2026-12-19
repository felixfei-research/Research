import BoseManyBondDyson
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Filter intervalIntegral
open scoped BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
namespace BoseTransfer
noncomputable section
set_option maxHeartbeats 4200000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dysonRemainder (A B : Mat ι) (n : ℕ) (t : ℝ) : Mat ι :=
  matExp (A+B) t - duhamel_iter_partial A B n t

lemma continuous_dysonRemainder (A B : Mat ι) (n : ℕ) :
    Continuous (dysonRemainder A B n) :=
  (matExp_continuous (A+B)).sub (duhamel_partial_cont A B n)

lemma dysonRemainder_succ (A B : Mat ι) (n : ℕ) (T : ℝ) :
    dysonRemainder A B (n+1) T =
      ∫ t in 0..T, matExp A (T-t)*B*dysonRemainder A B n t := by
  unfold dysonRemainder
  conv_lhs => rw [matExp_duhamel A B T,duhamel_iter_partial]
  rw [add_sub_add_left_eq_sub,← intervalIntegral.integral_sub]
  · simp_rw [mul_sub]
  all_goals apply Continuous.intervalIntegrable
  · exact (((matExp_continuous A).comp (continuous_const.sub continuous_id)).mul continuous_const).mul
      (matExp_continuous (A+B))
  · exact (((matExp_continuous A).comp (continuous_const.sub continuous_id)).mul continuous_const).mul
      (duhamel_partial_cont A B n)

lemma dysonRemainder_factorial_bound (A B : Mat ι) (M R : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hA : ∀ t ∈ Icc (0:ℝ) 1, ‖matExp A t‖ ≤ M)
    (h0 : ∀ t ∈ Icc (0:ℝ) 1, ‖dysonRemainder A B 0 t‖ ≤ R) :
    ∀ n T, T ∈ Icc (0:ℝ) 1 →
      ‖dysonRemainder A B n T‖ ≤ R*(M*‖B‖)^n*T^n/(n.factorial:ℝ) := by
  intro n
  induction n with
  | zero => intro T hT; simpa using h0 T hT
  | succ n ih =>
    intro T hT
    rw [dysonRemainder_succ]
    apply (intervalIntegral.norm_integral_le_integral_norm hT.1).trans
    let F : ℝ → Mat ι := fun t => matExp A (T-t)*B*dysonRemainder A B n t
    have hFc : Continuous F := (((matExp_continuous A).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (continuous_dysonRemainder A B n)
    let c := R*(M*‖B‖)^(n+1)/(n.factorial:ℝ)
    have hPoint (t : ℝ) (ht : t ∈ Icc 0 T) : ‖F t‖ ≤ c*t^n := by
      have hAt : T-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,by linarith [ht.1,hT.2]⟩
      have hRt := ih t ⟨ht.1,ht.2.trans hT.2⟩
      have he := (norm_mul_le (matExp A (T-t)*B) (dysonRemainder A B n t)).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      calc
        _ ≤ ‖matExp A (T-t)‖*‖B‖*‖dysonRemainder A B n t‖ := he
        _ ≤ M*‖B‖*(R*(M*‖B‖)^n*t^n/(n.factorial:ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hA _ hAt) (norm_nonneg _)) hRt
            (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))
        _ = _ := by unfold c; rw [pow_succ]; ring
    have hmono := intervalIntegral.integral_mono_on hT.1 (hFc.norm.intervalIntegrable (μ := volume) 0 T)
      ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable (μ := volume) 0 T) hPoint
    apply hmono.trans_eq
    rw [intervalIntegral.integral_const_mul]
    change c * (∫ t in 0..T, t^n) = _
    rw [integral_pow]
    have hF : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    unfold c
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,zero_pow (by omega : n+1 ≠ 0),sub_zero]
    field_simp

theorem dyson_exp_exact_tendsto (A B : Mat ι) :
    Tendsto (fun n => ∑ j ∈ Finset.range (n+1), simplexTerm A B j 1)
      atTop (𝓝 (matExp (A+B) 1)) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image
    ((matExp_continuous A).norm.continuousOn)
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image
    ((continuous_dysonRemainder A B 0).norm.continuousOn)
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0,by norm_num,rfl⟩)
  have hR' : 0 ≤ R := (norm_nonneg _).trans (hR ⟨0,by norm_num,rfl⟩)
  have hb n := dysonRemainder_factorial_bound A B M R hM' hR'
    (fun t ht => hM ⟨t,ht,rfl⟩) (fun t ht => hR ⟨t,ht,rfl⟩) n 1 (by norm_num)
  have hm : Tendsto (fun n : ℕ => R*(M*‖B‖)^n/(n.factorial:ℝ)) atTop (𝓝 0) := by
    have h := (NormedSpace.expSeries_summable (𝕂:=ℝ) (M*‖B‖)).tendsto_atTop_zero
    simpa [NormedSpace.expSeries,smul_eq_mul,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using h.const_mul R
  have ht : Tendsto (fun n => dysonRemainder A B n 1) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa using hb n) hm
  have h := (tendsto_const_nhds (x := matExp (A+B) 1) (f := atTop)).sub ht
  simp only [sub_zero] at h
  simp_rw [simplexTerm_eq_full _ _ _ _ (by norm_num : (0:ℝ) ≤ 1),sum_fullTerm_eq_iter,
    show ∀ n : ℕ, matExp (A+B) 1-dysonRemainder A B n 1 = duhamel_iter_partial A B n 1 by
      intro; unfold dysonRemainder; abel] at h ⊢
  exact h

theorem edgeMarked_heat_trace_exact {κ : Type*} [Fintype κ] (A : Mat ι) (B : κ → Mat ι)
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (hB : ∀ d, EntryNonneg (B d)) :
    (∑' n : ℕ, ∑ d : Fin n → κ, ∫⁻ x in timeSimplex n 1,
      ENNReal.ofReal (edgeMarkedTimeWord A B n 1 x d).trace) =
    ENNReal.ofReal (matExp (A+∑ d,B d) 1).trace := by
  let F (n : ℕ) : ℝ≥0∞ := ∑ d : Fin n → κ, ∫⁻ x in timeSimplex n 1,
      ENNReal.ofReal (edgeMarkedTimeWord A B n 1 x d).trace
  have hBsum : EntryNonneg (∑ d,B d) := by
    intro i j
    simpa only [Matrix.sum_apply] using Finset.sum_nonneg (fun d _ => hB d i j)
  have hTerm (n : ℕ) : F n = ENNReal.ofReal (simplexTerm A (∑ d,B d) n 1).trace := by
    unfold F
    rw [sum_edgeMarked_trace_integral A B hA hB n 1 zero_le_one,
      trace_simplex_integral A _ hA hBsum n 1 zero_le_one]
  have hnn (n : ℕ) : 0 ≤ (simplexTerm A (∑ d,B d) n 1).trace := by
    change 0 ≤ traceCLM (simplexTerm A (∑ d,B d) n 1)
    change 0 ≤ traceCLM (∫ x in timeSimplex n 1, timeWord A (∑ d,B d) n 1 x)
    rw [← traceCLM.integral_comp_comm (simplexTerm_integrable A (∑ d,B d) n 1)]
    apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (simplex_measurable n 1)] with x hx
    exact Finset.sum_nonneg (fun i _ => timeWord_nn_on A _ hA hBsum n zero_le_one x hx i i)
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp ((traceCLM.continuous.tendsto _).comp
    (dyson_exp_exact_tendsto A (∑ d,B d)))
  have ht' : Tendsto (fun n => ∑ j ∈ Finset.range (n+1), F j) atTop
      (𝓝 (ENNReal.ofReal (matExp (A+∑ d,B d) 1).trace)) := by
    convert ht using 1
    funext n
    simp_rw [hTerm,Function.comp_apply]
    change _ = ENNReal.ofReal (∑ j ∈ Finset.range (n+1), simplexTerm A (∑ d,B d) j 1).trace
    rw [Matrix.trace_sum,ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn j)]
  exact tendsto_nhds_unique
    ((ENNReal.tendsto_nat_tsum F).comp (tendsto_add_atTop_nat 1)) ht'

#print axioms edgeMarked_heat_trace_exact

theorem actualOpenBose_cutoff_trace_marked {L Q : ℕ} (β U μ J : ℝ) (hβJ : 0 ≤ β*J) :
    (∑' n : ℕ, ∑ d : Fin n → (Fin (L-1) × Bool), ∫⁻ x in timeSimplex n 1,
      ENNReal.ofReal (edgeMarkedTimeWord ((-β) • (BoseWinding.onsite U μ :
        Mat (WindingTilt.Config L Q))) (actualLatticeOpenMark β J) n 1 x d).trace) =
    ENNReal.ofReal (matExp ((-β) • (BoseWinding.H U μ J : Mat (WindingTilt.Config L Q))) 1).trace := by
  rw [edgeMarked_heat_trace_exact,actualLatticeOpenGenerator]
  · intro i j hij
    simp [BoseWinding.onsite,Matrix.diagonal_apply_ne _ hij]
  · rintro ⟨e,b⟩ i j
    unfold actualLatticeOpenMark
    rw [Matrix.smul_apply,smul_eq_mul]
    apply mul_nonneg hβJ
    cases b <;> simp [BoseWinding.ordinaryHop,WindingTilt.hop] <;> split <;> positivity

def actualCyclicNeighbor (L : ℕ) (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.val+1)%L,Nat.mod_lt _ hL⟩

def actualLatticeCycleMark {L Q : ℕ} (hL : 0 < L) (β J : ℝ) (d : Fin L × Bool) :
    Mat (WindingTilt.Config L Q) :=
  (β*J) • (if d.2 then BoseWinding.ordinaryHop (actualCyclicNeighbor L hL d.1) d.1
    else BoseWinding.ordinaryHop d.1 (actualCyclicNeighbor L hL d.1))

def actualBoseCycleHamiltonian {L Q : ℕ} (hL : 0 < L) (U μ J : ℝ) :
    Mat (WindingTilt.Config L Q) :=
  BoseWinding.onsite U μ - J • ∑ i : Fin L, (BoseWinding.ordinaryHop (actualCyclicNeighbor L hL i) i
      + BoseWinding.ordinaryHop i (actualCyclicNeighbor L hL i))

theorem actualLatticeCycleGenerator {L Q : ℕ} (hL : 0 < L) (β U μ J : ℝ) :
    ((-β) • (BoseWinding.onsite U μ : Mat (WindingTilt.Config L Q))) +
      (∑ d, actualLatticeCycleMark hL β J d) = (-β) • actualBoseCycleHamiltonian hL U μ J := by
  classical
  unfold actualLatticeCycleMark actualBoseCycleHamiltonian
  rw [Fintype.sum_prod_type]
  simp [← smul_add,← Finset.smul_sum,smul_sub,smul_smul,neg_mul,neg_smul]

theorem actualCycleBose_cutoff_trace_marked {L Q : ℕ} (hL : 3 ≤ L) (β U μ J : ℝ) (hβJ : 0 ≤ β*J) :
    let hp : 0 < L := by omega
    (∑' n : ℕ, ∑ d : Fin n → (Fin L × Bool), ∫⁻ x in timeSimplex n 1,
      ENNReal.ofReal (edgeMarkedTimeWord ((-β) • (BoseWinding.onsite U μ :
        Mat (WindingTilt.Config L Q))) (actualLatticeCycleMark hp β J) n 1 x d).trace) =
    ENNReal.ofReal (matExp ((-β) • (actualBoseCycleHamiltonian hp U μ J :
      Mat (WindingTilt.Config L Q))) 1).trace := by
  dsimp only
  rw [edgeMarked_heat_trace_exact,actualLatticeCycleGenerator]
  · intro i j hij
    simp [BoseWinding.onsite,Matrix.diagonal_apply_ne _ hij]
  · rintro ⟨e,b⟩ i j
    unfold actualLatticeCycleMark
    rw [Matrix.smul_apply,smul_eq_mul]
    apply mul_nonneg hβJ
    cases b <;> simp [BoseWinding.ordinaryHop,WindingTilt.hop] <;> split <;> positivity

#print axioms actualOpenBose_cutoff_trace_marked
#print axioms actualCycleBose_cutoff_trace_marked

#print axioms dyson_exp_exact_tendsto
end
end BoseTransfer
