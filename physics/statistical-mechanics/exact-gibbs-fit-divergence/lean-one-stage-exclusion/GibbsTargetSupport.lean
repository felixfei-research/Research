import GibbsCylLower
open scoped BigOperators
open Filter Set
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "S" => @src k
local notation "T" => @dst k
local notation "A" => Block k → ℝ

theorem literal_periodic_target_positive (f : A) (n : ℕ) (M : ℝ)
    (hE : ∀ (i : Fin (n+k+1)) (u : Fin (n+k+1)→Bool), cyclicEnergy f (flip i u)-cyclicEnergy f u ≤ M) (b : Block k) :
    (1-logistic M)^(k+1) ≤ periodicGibbsFlow f n b := by
  classical
  let N := n+k+1
  let E := cyclicEnergy f (n:=n)
  let Z := ∑ u, Real.exp (-E u)
  have hz : 0 < Z := cycZ_pos E
  have hN : (0:ℝ) < N := by dsimp [N]; positivity
  let c := (1-logistic M)^(k+1)
  have hW (i : Fin N) :
      c * Z ≤ ∑ u : Fin N→Bool, if cyclicWindow u i=b then Real.exp (-E u) else 0 := by
    let I := Finset.univ.image (windowIndex i)
    let v := Function.extend (windowIndex i) b (fun _=>false)
    have hI : I.card=k+1 := by simp [I,Finset.card_image_of_injective _ (windowIndex_injective i)]
    have he (u : Fin N→Bool) : cyclicWindow u i=b ↔ ∀ j∈I,u j=v j := by
      constructor
      · intro hx j hj
        obtain ⟨a,_, rfl⟩ := Finset.mem_image.mp hj
        exact (congrFun hx a).trans ((windowIndex_injective i).extend_apply b (fun _=>false) a).symm
      · intro hh
        funext a
        exact (hh _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)).trans
          ((windowIndex_injective i).extend_apply b (fun _=>false) a)
    have hh := finite_Gibbs_word_lower E M hE v I
    rw [hI] at hh
    have hEq : weightedEvent E (fun _ => True) = Z := by simp [weightedEvent,Z]
    rw [hEq] at hh
    refine hh.trans_eq ?_
    unfold weightedEvent
    apply Finset.sum_congr rfl
    intro u _
    by_cases hb : cyclicWindow u i=b
    · rw [if_pos ((he u).mp hb),if_pos hb]
    · have hb' : ¬∀ j∈I,u j=v j := fun h => hb ((he u).mpr h)
      rw [if_neg hb',if_neg hb]
  have hsum : (N:ℝ)*(c*Z) ≤ ∑ i : Fin N, ∑ u : Fin N→Bool,
      if cyclicWindow u i=b then Real.exp (-E u) else 0 := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hW i))
  unfold periodicGibbsFlow cycExpectation sampleFlow
  apply (le_div_iff₀ hz).2
  dsimp only
  simp_rw [← mul_div_assoc,Finset.mul_sum,← Finset.sum_div,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_comm]
  apply (le_div_iff₀ hN).2
  change c*Z*(N:ℝ) ≤ _
  rw [mul_comm (c*Z)]
  exact hsum

theorem rareWord_mean_of_thermal_target (f : A) (r : A)
    (ls : ℕ → ℕ) (hlim : Tendsto (fun n => periodicGibbsFlow f (ls n)) atTop (nhds r))
    (M : ℝ) (hE : ∀ (n : ℕ) (i : Fin (n+k+1)) (u : Fin (n+k+1)→Bool), u i=true → cyclicEnergy f (flip i u)-cyclicEnergy f u ≤ M) :
    mean r wholeWordPenalty ≤ (logistic M)^(k+1) / ((k+1:ℕ):ℝ) := by
  have hcont : Continuous (fun r : A => mean r wholeWordPenalty) := by
    unfold mean
    exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)
  apply le_of_tendsto (hcont.continuousAt.tendsto.comp hlim)
  exact Eventually.of_forall (fun n => by
    change mean (periodicGibbsFlow f (ls n)) wholeWordPenalty ≤ _
    rw [periodic_flow_energy_mean]
    have hp : (0:ℝ) < ((ls n+k+1:ℕ):ℝ) := by positivity
    apply (div_le_iff₀ hp).2
    have h := weighted_cyclic_word_penalty_le f M (hE (ls n))
    convert h using 1
    ring)

theorem thermal_target_full_support (f : A) (r : A)
    (ls : ℕ → ℕ) (hlim : Tendsto (fun n => periodicGibbsFlow f (ls n)) atTop (nhds r))
    (M : ℝ) (hE : ∀ (n : ℕ) (i : Fin (n+k+1)) (u : Fin (n+k+1)→Bool), cyclicEnergy f (flip i u)-cyclicEnergy f u ≤ M) :
    ∀ b, 0 < r b := by
  intro b
  have ht := ((continuous_apply b).continuousAt.tendsto).comp hlim
  have hh : (1-logistic M)^(k+1) ≤ r b :=
    ge_of_tendsto ht (Eventually.of_forall (fun n => literal_periodic_target_positive f (ls n) M (hE _) b))
  exact (pow_pos (sub_pos.mpr (logistic_lt_one M)) _).trans_le hh
#print axioms thermal_target_full_support
#print axioms rareWord_mean_of_thermal_target
end GibbsFit.Binary
