import GibbsBlockBoltzmann
open scoped BigOperators
open Function Set Filter MeasureTheory
namespace GibbsFit.Binary
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem finite_heatBath_unique_invariant (q p : Word I→ℝ) (hq : ∀ x,0<q x)
    (hqs : ∑ x,q x=1) (hps : ∑ x,p x=1)
    (hi : ∀ i y, (∑ x,p x*gibbsHeatBath q i x y)=p y) :
    p=q := by
  classical
  let r (x : Word I) := p x/q x
  let M := Finset.univ.sup' Finset.univ_nonempty r
  have hm (x : Word I) : r x≤M := Finset.le_sup' r (Finset.mem_univ x)
  obtain ⟨x₀,_,hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
  change M = r x₀ at hx₀
  have he (i : I) (x : Word I) : (∑ y, r y*gibbsHeatBath q i x y)=r x := by
    have hs : (∑ y, r y*gibbsHeatBath q i x y)*q x=p x := by
      rw [Finset.sum_mul,← hi i x]
      apply Finset.sum_congr rfl
      intro y _
      rw [mul_assoc,mul_comm (gibbsHeatBath q i x y) (q x),
        gibbsHeatBath_weighted_balance q i x y,← mul_assoc]
      unfold r
      rw [div_mul_cancel₀ _ (hq y).ne']
    exact (eq_div_iff (hq x).ne').mpr hs
  have hprop (i : I) (x : Word I) (hx : r x=M) (b : Bool) : r (update x i b)=M := by
    let y := update x i b
    have hy : 0<gibbsHeatBath q i x y := by
      unfold gibbsHeatBath
      rw [if_pos (agreesAway_update i x b)]
      exact div_pos (hq _) (fiberMass_pos q hq i x)
    have hdiff : (∑ y, (M-r y)*gibbsHeatBath q i x y)=0 := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,gibbsHeatBath_sum q hq,he,hx,mul_one,sub_self]
    have hs : (M-r y)*gibbsHeatBath q i x y ≤ 0 := by
      rw [← hdiff]
      exact Finset.single_le_sum (fun w _=>mul_nonneg (sub_nonneg.mpr (hm w))
        (gibbsHeatBath_nonneg q hq i x w)) (Finset.mem_univ y)
    refine le_antisymm (hm y) ?_
    by_contra! hlt
    exact (not_lt_of_ge hs) (mul_pos (sub_pos.mpr hlt) hy)
  have hall (t : Word I) : r t=M := by
    let W (J : Finset I) : Word I := fun i => if i ∈ J then t i else x₀ i
    have hW (J : Finset I) : r (W J)=M := by
      induction J using Finset.induction with
      | empty => simpa only [W,Finset.notMem_empty,if_false] using hx₀.symm
      | @insert i J hi ih =>
        have hEq : W (insert i J) = update (W J) i (t i) := by
          funext j
          by_cases hj : j=i
          · subst j
            simp [W]
          · simp [W,hj,update_of_ne hj]
        rw [hEq]
        exact hprop i (W J) ih _
    simpa only [W,Finset.mem_univ,if_true] using hW Finset.univ
  have hf (x : Word I) : p x = M*q x := (div_eq_iff (hq x).ne').mp (hall x)
  have hf' := hps
  simp_rw [hf] at hf'
  rw [← Finset.mul_sum,hqs,mul_one] at hf'
  funext x
  simp [hf,hf']
#print axioms finite_heatBath_unique_invariant
end GibbsFit.Binary

