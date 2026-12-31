import RKActualStageLocality
import RKUniformOrderFiveCertificate
import RKUnifiedPhysicalTableau
import RK10OrderFour
import RK10OrderFiveObstruction
open Filter Set Metric
open scoped Topology BigOperators
namespace RKFullPaper
open RKUniform
noncomputable section

def ActualOrderAtLeast {n} (A : Tableau n) (p : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ × E → E) (y : ℝ → E) (t : ℝ),
    ContDiffAt ℝ (p+1 : ℕ) f (t,y t) →
    (∀ᶠ s in 𝓝 t, HasDerivAt y (f (s,y s)) s) →
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ ∀ h : ℝ, 0<h → h<δ →
      ‖step A t h (y t) (fun s x => f (s,x)) - y (t+h)‖ ≤ C*h^(p+1)

def ActualOrderExactly {n} (A : Tableau n) (p : ℕ) : Prop :=
  ActualOrderAtLeast A p ∧ ¬ ActualOrderAtLeast A (p+1)

theorem actual_order_five_implies_plane {n} (A : Tableau n) (h : ActualOrderAtLeast A 5) :
    classicalOrderAtLeastFivePlane A := by
  intro f y t hf hy
  exact h Plane5 f y t (hf.contDiffAt.of_le (by simp)) hy

theorem ten_order_four : ActualOrderAtLeast tenTableau 4 := by
  intro E _ _ _ f y t hf hODE
  have hy := local_solution_smooth f y t 5 (by simpa using hf) hODE
  have hF : ContDiffAt ℝ 5 (Function.uncurry (fun s x => f (s,x))) (t,y t) := by simpa using hf
  obtain ⟨C,δ,hC,hδ,hb⟩ := RK10.local_order_four t (y t) (fun s x => f (s,x)) y hF hy rfl hODE
  refine ⟨C+1,δ,by linarith,hδ,?_⟩
  intro h hh hhδ
  rw [ten_step_eq]
  exact (hb h hh.le hhδ.le).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem ten_not_order_five : ¬ ActualOrderAtLeast tenTableau 5 := by
  intro h
  have hf : ContDiffAt ℝ 6 (fun p : ℝ×ℝ => RK10.quarticField p.1 p.2) (0,RK10.quarticSolution 0) := by
    unfold RK10.quarticField
    fun_prop
  obtain ⟨C,δ,_,hδ,hb⟩ := h ℝ (fun p => RK10.quarticField p.1 p.2) RK10.quarticSolution 0 hf
    (Filter.Eventually.of_forall RK10.quarticSolution_solves)
  apply RK10.actual_order_five_obstruction.2.2
  refine ⟨C,δ,hδ,fun h hh hhδ => ?_⟩
  simpa [ten_step_eq,RK10.quarticSolution_initial,Real.norm_eq_abs] using hb h hh hhδ

theorem ten_order_exactly_four : ActualOrderExactly tenTableau 4 :=
  ⟨ten_order_four,ten_not_order_five⟩

end
end RKFullPaper
#print axioms RKFullPaper.actual_order_five_implies_plane
#print axioms RKFullPaper.ten_order_exactly_four
