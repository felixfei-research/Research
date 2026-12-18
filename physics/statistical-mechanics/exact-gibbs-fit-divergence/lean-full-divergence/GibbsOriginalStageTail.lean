import GibbsBlockCylinderBridge
open scoped BigOperators ENNReal
open Set Function Filter MeasureTheory ProbabilityTheory
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "A" => Block k→ℝ

theorem coeffExtend_of_lifted_coeff (a : Fin (k+1)→ℝ) {m : ℕ} (h : k≤m) :
    coeffExtend (fun r : Fin (m+1)=>coeffExtend a r.val) = coeffExtend a := by
  funext r
  by_cases hr : r<m+1
  · unfold coeffExtend
    rw [dif_pos hr]
  · have hkr : ¬r<k+1 := by omega
    unfold coeffExtend
    rw [dif_neg hr,dif_neg hkr]

theorem actual_pair_stage_correctness_with_l1_tail_budget
    (a : Fin (k+1)→ℝ) (ha0 : a 0=0) (r : Fin (k+1)) (hr : 0<r.val) (R : ℕ) (hR : R<r.val)
    (W : Submodule ℝ A) (hAm : finitePairPotential a ∈ W) (hW : ∀ w : W, ShortBlock R w.val)
    (t M : ℝ) (ht : 0<t) (hM : 0<M)
    (hθ : 2*(∑' j, |coeffExtend (fun v=>a v+(if v=r then t else 0)) j|)<1) :
    let f := finitePairPotential a
    let anew : Fin (k+1)→ℝ := fun v=>a v+(if v=r then t else 0)
    let afull := coeffExtend anew
    ∃ (d : ℕ) (budget : ℝ), 0<budget ∧
      let L := liftBlockLM (show k≤k+d by omega)
      let b := Fin.castLE (Nat.succ_le_succ (show k≤k+d by omega)) r
      let V := W.map L ⊔ Submodule.span ℝ {bond b+(16*M/t) • wholeWordPenalty}
      let base := L f+t • bond b
      ∀ (c : ℕ→ℝ) (hc0 : c 0=0) (hc : Summable (fun j=>|c j|))
        (ν : Measure Configuration) [IsProbabilityMeasure ν] (hν : MeasurePreserving shift ν ν)
        (hDLR : HasPairDLR c ν),
        (∑' j, |afull j-c j|)<budget →
        let q : Block (k+d)→ℝ := cylinderMass ν
        let hq := cylinderMass_is_flow ν hν
        (∃ x : V, ∀ y : V, exactBinaryObjective q hq x.val ≤ exactBinaryObjective q hq y.val) ∧
        ∀ x : V, (∀ y : V, exactBinaryObjective q hq x.val ≤ exactBinaryObjective q hq y.val) →
          2*M < quotientNorm (blockInteraction (x.val-base)) := by
  classical
  let f := finitePairPotential a
  let anew : Fin (k+1)→ℝ := fun v=>a v+(if v=r then t else 0)
  let afull := coeffExtend anew
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr
  have ha0' : anew 0=0 := by simp [anew,ha0,hr0.symm]
  have hzero : afull 0=0 := (coeffExtend_fin anew 0).trans ha0'
  have hafull := coeffExtend_summable_abs anew
  obtain ⟨d,p,hp,F,ε,hF,hε,hP,hlim,hnear⟩ :=
    actual_one_stage_cylinder_neighborhood_escape f r hr R hR W hAm hW t M ht hM
  let s : Fin (k+d+1)→ℝ := fun v=>coeffExtend anew v.val
  have hs0 : s 0=0 := hzero
  have lf : liftBlock (show k≤k+d by omega) (f+t • bond r) = finitePairPotential s := by
    rw [finitePairPotential_add_bond a r t]
    exact lift_finitePairPotential anew (k+d) (by omega)
  have hp' : Tendsto (fun n=>periodicGibbsFlow (finitePairPotential s) (n-d)) (F:Filter ℕ) (nhds p) := by
    simpa only [profileSeq,lf] using hlim
  obtain ⟨η,hη,hηs,hηg,hηblock⟩ := literal_finite_pair_profile_is_DLR F (fun n=>n-d)
      ((tendsto_sub_atTop_nat d).mono_left hF) s hs0 p hp'
  letI := hη
  have hηDLR : HasPairDLR afull η := by
    have he : coeffExtend s = afull := coeffExtend_of_lifted_coeff anew (by omega)
    rwa [he] at hηg
  let D := 1-2*(∑' j,|afull j|)
  have hD : 0<D := sub_pos.mpr hθ
  let budget : ℝ := ε*D/(k+d+1:ℕ)
  have hbudget : 0<budget := by
    dsimp [budget]
    exact div_pos (mul_pos hε hD) (by positivity)
  refine ⟨d,budget,hbudget,?_⟩
  dsimp only
  intro c hc0 hc ν _ hν hDLR htail
  have hh := exact_DLR_block_profile_continuity (k:=k+d) afull c hzero hc0 hafull hc hθ η ν hηDLR hDLR
  rw [hηblock,norm_sub_rev] at hh
  refine hnear (cylinderMass ν) (cylinderMass_is_flow ν hν) (hh.trans_lt ?_)
  let K : ℝ := (k+d+1:ℕ)
  have hK : 0<K := by dsimp [K]; positivity
  change K*((∑' j,|afull j-c j|)/D)<ε
  have hcat : K*(ε*D/K/D)=ε := by field_simp <;> ring
  exact (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right htail hD) hK).trans_eq hcat
#print axioms actual_pair_stage_correctness_with_l1_tail_budget
end GibbsFit.Binary

