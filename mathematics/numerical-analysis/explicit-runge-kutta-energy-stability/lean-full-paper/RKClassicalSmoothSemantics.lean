import RKUnifiedClassicalOrder
open Filter Set Metric
open scoped Topology BigOperators
namespace RKFullPaper
open RKUniform

def SmoothClassicalOrder {n} (A : Tableau n) (p : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ × E → E) (y : ℝ → E) (t : ℝ),
    (∀ m : ℕ, ContDiffAt ℝ m f (t,y t)) →
    (∀ᶠ s in 𝓝 t, HasDerivAt y (f (s,y s)) s) →
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ ∀ h : ℝ, 0<h → h<δ →
      ‖step A t h (y t) (fun s x => f (s,x)) - y (t+h)‖ ≤ C*h^(p+1)

def SmoothClassicalExactOrder {n} (A : Tableau n) (p : ℕ) : Prop :=
  SmoothClassicalOrder A p ∧ ¬ SmoothClassicalOrder A (p+1)

theorem finite_order_implies_smooth {n} (A : Tableau n) (p : ℕ) (hp : ActualOrderAtLeast A p) :
    SmoothClassicalOrder A p := by
  intro E _ _ _ f y t hf hy
  exact hp E f y t (hf (p+1)) hy

theorem smooth_order_mono {n} (A : Tableau n) {p q : ℕ} (hpq : p≤q)
    (hq : SmoothClassicalOrder A q) : SmoothClassicalOrder A p := by
  intro E _ _ _ f y t hf hy
  obtain ⟨C,δ,hC,hδ,hb⟩ := hq E f y t hf hy
  refine ⟨C,min δ 1,hC,lt_min hδ zero_lt_one,?_⟩
  intro h hh hδ'
  have h1 : h≤1 := (hδ'.trans_le (min_le_right _ _)).le
  exact (hb h hh (hδ'.trans_le (min_le_left _ _))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.le h1 (Nat.succ_le_succ hpq)) hC.le)

theorem smooth_order_five_implies_plane {n} (A : Tableau n) (h : SmoothClassicalOrder A 5) :
    classicalOrderAtLeastFivePlane A := by
  intro f y t hf hy
  exact h Plane5 f y t (fun m=>hf.contDiffAt.of_le (by simp)) hy

theorem ten_smooth_exact_four : SmoothClassicalExactOrder tenTableau 4 := by
  refine ⟨finite_order_implies_smooth _ _ ten_order_four,?_⟩
  intro h
  have hf (m : ℕ) : ContDiffAt ℝ m (fun p : ℝ×ℝ => RK10.quarticField p.1 p.2) (0,RK10.quarticSolution 0) := by
    unfold RK10.quarticField
    fun_prop
  obtain ⟨C,δ,_,hδ,hb⟩ := h ℝ (fun p => RK10.quarticField p.1 p.2) RK10.quarticSolution 0 hf
    (Filter.Eventually.of_forall RK10.quarticSolution_solves)
  apply RK10.actual_order_five_obstruction.2.2
  refine ⟨C,δ,hδ,fun h hh hhδ => ?_⟩
  simpa [ten_step_eq,RK10.quarticSolution_initial,Real.norm_eq_abs] using hb h hh hhδ

end RKFullPaper
#print axioms RKFullPaper.smooth_order_mono
#print axioms RKFullPaper.ten_smooth_exact_four
