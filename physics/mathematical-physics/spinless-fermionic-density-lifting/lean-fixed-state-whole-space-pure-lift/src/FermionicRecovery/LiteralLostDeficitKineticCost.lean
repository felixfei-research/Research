import FermionicRecovery.LiteralPhysicalExactDeficit
import FermionicRecovery.PhysicalDeficitCostFromActualComponents
import FermionicRecovery.ActualWeightedPhysicalH1Cost

/-!
# Charge the literal deficit root to the actual complex lost branches
For each branch both real components are the true wavefunction
components. The finite product index is reindexed exactly; every Fisher
sum is the first physical particle's kinetic contribution, dominated by
the total actual lost kinetic. The goal is the actual named literal
deficit root and its own axis-cell form, not a generic positive proxy.
-/
open MeasureTheory Set Filter Function
open scoped Topology BigOperators ContDiff
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1300000

variable {d n : ℕ}

theorem literal_physical_lost_deficit_cost
    (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (ψ : PhysicalConfig d n → ℂ)
    (p : Fin (d+1) → PhysicalPoint d → ℝ)
    (q : Fin (n+1) → PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hD : Measurable (fun x => minimumSlackRoot ε (a x) (b x)))
    (hD₂ : Integrable (fun x => (minimumSlackRoot ε (a x) (b x))^2) volume)
    (hp : ∀ i, Measurable (p i) ∧ Integrable (fun x => (p i x)^2) volume ∧
      IsWeakEuclidCoordDerivative i (fun x => minimumSlackRoot ε (a x) (b x)) (p i))
    (hL : ∀ j : Fin (n+1), ActualComplexStateWeakData (literalPhysicalLost δ ε a b ψ j.val) (q j)) :
    let R := literalPhysicalDeficitRoot δ ε a b ψ
    let B : AxisCell d → ℝ := R ∘ (axisSplit d).symm
    Measurable B ∧ (∀ x, 0 ≤ B x) ∧ Integrable (fun x => B x^2) (AxisCellVolume d) ∧
    ∃ g : Fin (d+1) → PhysicalPoint d → ℝ,
      (∀ i, Measurable (g i) ∧ Integrable (fun x => (g i x)^2) volume ∧
        IsWeakEuclidCoordDerivative i (B ∘ axisSplit d) (g i)) ∧
      actualRootKineticPlusLocalization δ B g ≤
        ((∑ i, ∫ x, (p i x)^2)+(δ^2)⁻¹*(∫ x, (minimumSlackRoot ε (a x) (b x))^2))+
          ∑ j : Fin (n+1), actualComplexLocalizationH1 δ (literalPhysicalLost δ ε a b ψ j.val) (q j) := by
  classical
  let L (j : Fin (n+1)) := literalPhysicalLost δ ε a b ψ j.val
  let s (x : PhysicalPoint d) := minimumSlackRoot ε (a x) (b x)
  let f := actualFiniteLostComponents δ ε a b ψ
  let e := Fintype.equivFin (Fin (n+1) × Fin 2)
  let h (l : Fin (Fintype.card (Fin (n+1) × Fin 2))) (i : Fin (d+1)) (X : PhysicalConfig d n) : ℝ :=
    Fin.cases (motive := fun _ : Fin 2 => ℝ)
      (q (e.symm l).1 (0,i) X).re (fun _ => (q (e.symm l).1 (0,i) X).im) (e.symm l).2
  have hfzero (j : Fin (n+1)) : f (e (j,0)) = (fun X => (L j X).re) :=
    actualFiniteLostComponents_zero δ ε a b ψ j
  have hfsucc (j : Fin (n+1)) (c : Fin 1) : f (e (j,c.succ)) = (fun X => (L j X).im) :=
    actualFiniteLostComponents_succ δ ε a b ψ j c
  have hfone (j : Fin (n+1)) : f (e (j,1)) = (fun X => (L j X).im) :=
    actualFiniteLostComponents_one δ ε a b ψ j
  have hhzero (j : Fin (n+1)) (i : Fin (d+1)) :
      h (e (j,0)) i = (fun X => (q j (0,i) X).re) := by
    funext X
    simp only [h,e,Equiv.symm_apply_apply,Fin.cases_zero]
  have hhsucc (j : Fin (n+1)) (c : Fin 1) (i : Fin (d+1)) :
      h (e (j,c.succ)) i = (fun X => (q j (0,i) X).im) := by
    funext X
    simp only [h,e,Equiv.symm_apply_apply,Fin.cases_succ]
  have hhone (j : Fin (n+1)) (i : Fin (d+1)) :
      h (e (j,1)) i = (fun X => (q j (0,i) X).im) := by
    have hOne : (1:Fin 2) = (0:Fin 1).succ := by decide
    rw [hOne]
    exact hhsucc j 0 i
  have hFM (l : Fin (Fintype.card (Fin (n+1) × Fin 2))) : Measurable (f l) := by
    obtain ⟨⟨j,c⟩,rfl⟩ := e.surjective l
    cases c using Fin.cases with
    | zero =>
      rw [hfzero]
      exact Complex.continuous_re.measurable.comp (hL j).1
    | succ c =>
      rw [hfsucc]
      exact Complex.continuous_im.measurable.comp (hL j).1
  have hF₂ (l : Fin (Fintype.card (Fin (n+1) × Fin 2))) : Integrable (fun X => (f l X)^2) volume := by
    obtain ⟨⟨j,c⟩,rfl⟩ := e.surjective l
    have hV := physical_complex_real_im_memLp (L j) (hL j).1 (hL j).2.1
    cases c using Fin.cases with
    | zero =>
      rw [hfzero]
      exact hV.1.integrable_sq
    | succ c =>
      rw [hfsucc]
      exact hV.2.integrable_sq
  have hTrue (l : Fin (Fintype.card (Fin (n+1) × Fin 2))) (i : Fin (d+1)) :
      Measurable (h l i) ∧ Integrable (fun X => (h l i X)^2) volume ∧
      IsWeakDirectionalDerivative (μ := volume) (latticeCoordinateDirection (0 : Fin (n+1)) i) (f l) (h l i) := by
    obtain ⟨⟨j,c⟩,rfl⟩ := e.surjective l
    have hV := (hL j).2.2 (0,i)
    have hl := physical_complex_real_im_memLp (q j (0,i)) hV.1 hV.2.1
    cases c using Fin.cases with
    | zero =>
      rw [hfzero,hhzero]
      exact ⟨Complex.continuous_re.measurable.comp hV.1,hl.1.integrable_sq,hV.2.2.1⟩
    | succ c =>
      rw [hfsucc,hhsucc]
      exact ⟨Complex.continuous_im.measurable.comp hV.1,hl.2.integrable_sq,hV.2.2.2⟩
  have hMass : (∑ l, ∫ X, (f l X)^2) = ∑ j : Fin (n+1), ∫ X, Complex.normSq (L j X) := by
    rw [← Equiv.sum_comp e (fun l => ∫ X, (f l X)^2),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.sum_univ_two,Function.comp_apply,hfzero,hfone]
    have hV := physical_complex_real_im_memLp (L j) (hL j).1 (hL j).2.1
    rw [← integral_add hV.1.integrable_sq hV.2.integrable_sq]
    simp only [Complex.normSq_apply,← pow_two]
  have hGradEq :
      (∑ l, ∑ i, ∫ X, (h l i X)^2) =
        ∑ j : Fin (n+1), ∑ i, ∫ X, Complex.normSq (q j (0,i) X) := by
    rw [← Equiv.sum_comp e (fun l => ∑ i, ∫ X, (h l i X)^2),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.sum_univ_two,Function.comp_apply,hhzero,hhone,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hData := (hL j).2.2 (0,i)
    have hV := physical_complex_real_im_memLp (q j (0,i)) hData.1 hData.2.1
    rw [← integral_add hV.1.integrable_sq hV.2.integrable_sq]
    simp only [Complex.normSq_apply,← pow_two]
  have hGrad :
      (∑ l, ∑ i, ∫ X, (h l i X)^2) ≤ ∑ j : Fin (n+1), actualComplexKinetic (q j) := by
    rw [hGradEq]
    apply Finset.sum_le_sum
    intro j _
    unfold actualComplexKinetic
    rw [Fintype.sum_prod_type]
    let E (l : Fin (n+1)) : ℝ :=
      ∑ i : Fin (d+1), ∫ X : PhysicalConfig d n, Complex.normSq (q j (l,i) X)
    change E 0 ≤ ∑ l, E l
    refine Finset.single_le_sum (f := E) (fun l _ => ?_) (Finset.mem_univ (0 : Fin (n+1)))
    change 0 ≤ ∑ i : Fin (d+1), ∫ X : PhysicalConfig d n, Complex.normSq (q j (l,i) X)
    exact Finset.sum_nonneg (fun i _ => integral_nonneg (fun X => Complex.normSq_nonneg (q j (l,i) X)))
  have hC := literal_physical_deficit_cost_from_true_components δ s f hD hD₂ hFM hF₂ p h
    (fun i => (hp i).1) (fun i => (hp i).2.1) (fun l i => (hTrue l i).1)
    (fun l i => (hTrue l i).2.1) (fun i => (hp i).2.2) (fun l i => (hTrue l i).2.2)
  obtain ⟨hM,hB,hB₂,g,hg,hI⟩ := hC
  refine ⟨hM,hB,hB₂,g,hg,?_⟩
  rw [hMass] at hI
  refine hI.trans ((add_le_add_right (add_le_add_left hGrad (∑ i, ∫ x, (p i x)^2)) _).trans_eq ?_)
  simp only [actualComplexLocalizationH1,s,Finset.sum_add_distrib,← Finset.mul_sum,L]
  ring

end FermionicRecovery
