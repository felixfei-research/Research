import RKTenComplexOriginal
import RK10OrderFiveObstruction
open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace
namespace RKFullPaper
open RKUniform
noncomputable section

def ComplexSmoothOrder {n} (A : Tableau n) (p : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
    letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
    ∀ (f : ℝ×E→E) (y : ℝ→E) (t : ℝ),
    (∀ m : ℕ, ContDiffAt ℝ m f (t,y t)) → (∀ᶠ s in 𝓝 t, HasDerivAt y (f (s,y s)) s) →
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ ∀ h : ℝ, 0<h → h<δ → ‖step A t h (y t) (fun s x=>f (s,x))-y (t+h)‖≤C*h^(p+1)

def quarticComplexField (t : ℝ) (_ : ℂ) : ℂ := (t^4:ℝ)
def quarticComplexSolution (t : ℝ) : ℂ := (RK10.quarticSolution t:ℝ)

theorem ten_complex_error (h : ℝ) :
    letI : InnerProductSpace ℝ ℂ := InnerProductSpace.rclikeToReal ℂ ℂ
    step tenTableau 0 h (0:ℂ) quarticComplexField - quarticComplexSolution h = ((h^5/1920:ℝ):ℂ) := by
  letI : InnerProductSpace ℝ ℂ := InnerProductSpace.rclikeToReal ℂ ℂ
  rw [ten_step_eq]
  unfold RK10.step RK10.K quarticComplexField quarticComplexSolution
  have hreal := RK10.quartic_actual_local_error h
  unfold RK10.step RK10.K RK10.quarticField at hreal
  have hh := congrArg Complex.ofRealCLM hreal
  simp only [map_sub,map_add,map_zero,map_smul,map_sum] at hh
  exact hh

theorem ten_complex_exact_order_four : ComplexSmoothOrder tenTableau 4 ∧ ¬ComplexSmoothOrder tenTableau 5 := by
  constructor
  · intro E _ _ _ f y t hf hy
    exact ten_complex_local_order E f y t (hf 5) hy
  · intro h
    letI : InnerProductSpace ℝ ℂ := InnerProductSpace.rclikeToReal ℂ ℂ
    have hODE (t : ℝ) : HasDerivAt quarticComplexSolution (quarticComplexField t (quarticComplexSolution t)) t := by
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (RK10.quarticSolution_solves t)
    have hf (m : ℕ) : ContDiffAt ℝ m (fun p : ℝ × ℂ => quarticComplexField p.1 p.2) (0,quarticComplexSolution 0) := by
      change ContDiffAt ℝ m (Complex.ofRealCLM ∘ (fun p : ℝ × ℂ=>p.1^4)) (0,quarticComplexSolution 0)
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (by fun_prop)
    obtain ⟨C,δ,hC,hδ,hb⟩ := h ℂ (fun p => quarticComplexField p.1 p.2) quarticComplexSolution 0 hf (Filter.Eventually.of_forall hODE)
    apply RK10.actual_order_five_obstruction.2.2
    refine ⟨C,δ,hδ,fun h hh hd=>?_⟩
    have he := hb h hh hd
    have h0 : quarticComplexSolution 0=0 := by simp [quarticComplexSolution,RK10.quarticSolution_initial]
    rw [h0,zero_add,ten_complex_error,Complex.norm_real] at he
    rwa [RK10.quartic_actual_local_error]

end
end RKFullPaper
#print axioms RKFullPaper.ten_complex_exact_order_four
