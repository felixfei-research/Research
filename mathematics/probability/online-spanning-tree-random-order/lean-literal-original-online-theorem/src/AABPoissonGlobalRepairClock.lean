import AABPoissonGlobalClock
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid

theorem positiveReserveLogClock_inj {η x y : ℝ} (hη : 0<η) (hx : x<1) (hy : y<1)
    (h : Real.log (η/(1-x)) = Real.log (η/(1-y))) : x=y := by
  have hp := congrArg Real.exp h
  rw [Real.exp_log (div_pos hη (sub_pos.mpr hx)), Real.exp_log (div_pos hη (sub_pos.mpr hy))] at hp
  field_simp [ne_of_gt hη,ne_of_gt (sub_pos.mpr hx),ne_of_gt (sub_pos.mpr hy)] at hp
  nlinarith

theorem repairStrictPastAtom_log_distinct_of_global {n : ℕ} {η : ℝ} (hη : 0<η)
    {p : UnboundedPoissonTape n}
    (h : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1)) (t : ℝ) :
    Injective (Prod.fst ∘ (@repairStrictPastAtom n η t p)) := by
  let e : repairStrictPastIndex η t p → (Σ j : ℕ, Fin (p j).1) :=
    fun i => ⟨i.1.val,i.2.val⟩
  have he : Injective e := by
    rintro ⟨i,ui⟩ ⟨j,uj⟩ H
    have hj : i=j := Fin.ext (congrArg Sigma.fst H)
    subst j
    have hk : ui.val=uj.val := by
      simpa [e] using eq_of_heq (Sigma.mk.inj H).2
    exact congrArg (Sigma.mk i) (Subtype.ext hk)
  intro i j H
  have ht (u : repairStrictPastIndex η t p) : ((p u.1.val).2 u.2.val).1 < 1 :=
    u.2.property.1.2.1
  apply he
  apply h
  exact positiveReserveLogClock_inj hη (ht i) (ht j) H

theorem unbounded_poisson_every_repair_prefix_distinct {n : ℕ} (hn : 2≤n) {η : ℝ} (hη : 0<η) :
    ∀ᵐ p ∂unboundedPoissonTapeLaw n hn, ∀ t : ℝ,
      Injective (Prod.fst ∘ (@repairStrictPastAtom n η t p)) :=
  (unbounded_poisson_global_clock_distinct hn).mono
    fun _ h t => repairStrictPastAtom_log_distinct_of_global hη h t

#print axioms unbounded_poisson_every_repair_prefix_distinct
end AABFluid
