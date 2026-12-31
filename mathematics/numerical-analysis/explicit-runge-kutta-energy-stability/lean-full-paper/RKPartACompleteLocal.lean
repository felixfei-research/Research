import RKGlobalToLocalOrder
import RKHistoryPhysicalBridge
open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace
namespace RKFullPaper
open RKUniform
noncomputable section

def PointwiseAutonomous {n} (A : Tableau n) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → E) (u : E), (∀ x, ⟪x,f x⟫_ℝ≤0) →
    (∃ R L : ℝ, 0<R ∧ 0≤L ∧ ∀ x y, ‖x-u‖≤R → ‖y-u‖≤R → ‖f x-f y‖≤L*‖x-y‖) →
    (f u=0 → ∀ h : ℝ, step A 0 h u (fun _ x=>f x)=u) ∧
    (f u≠0 → ∃ δ : ℝ, 0<δ ∧ ∀ h : ℝ, 0<h → h≤δ → ‖step A 0 h u (fun _ x=>f x)‖<‖u‖)

theorem triangular_data_smooth (k m : ℕ) :
    ContDiff ℝ m (fun p : ℝ × RKPartAHistory.RKStageSpace 2 => RKPartAHistory.triangularPartAField k p.1 p.2) := by
  unfold RKPartAHistory.triangularPartAField
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ m (fun x : ℝ × RKPartAHistory.RKStageSpace 2 => x.1^k)
    fun_prop
  · change ContDiff ℝ m (fun x : ℝ × RKPartAHistory.RKStageSpace 2 => x.1^k*(x.2 0-x.1^(k+1)/((k:ℝ)+1)))
    have hcoord : ContDiff ℝ m (fun x : ℝ × RKPartAHistory.RKStageSpace 2 => x.2 0) := by
      let P : RKPartAHistory.RKStageSpace 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
      exact P.contDiff.comp contDiff_snd
    fun_prop

theorem partA_full_original (k : ℕ) (hk : 0<k) :
    ∃ A : Tableau (1+(4*k+1)*(2*k)), (∀ i,A.c i=∑ j,A.a i j) ∧
      PointwiseAutonomous A ∧ ActualOrderAtLeast A (2*k+1) ∧ SmoothClassicalExactOrder A (2*k+1) := by
  obtain ⟨T,hr,hener,horder,hzero,hsolve,hdef⟩ := RKPartAHistory.partA_unbounded_classical_order_pointwise_energy k hk
  let A := frompartATableau T
  have hstep (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (t h : ℝ) (u : E) (f : ℝ → E → E) : RKPartAHistory.step T t h u f=step A t h u f := by
    simpa [A] using partA_step_eq A t h u f
  have he : PointwiseAutonomous A := by
    intro E _ _ _ f u hRad hLocal
    obtain ⟨hfix,hstrict⟩ := hener E f u hRad hLocal
    constructor
    · intro heq h; rw [← hstep]; exact hfix heq h
    · intro hn; obtain ⟨δ,hδ,hb⟩:=hstrict hn; exact ⟨δ,hδ,fun h hh hhd => by rw [← hstep]; exact hb h hh hhd⟩
  have hG : GlobalShiftedOrder A (2*k+1) := by
    intro E _ _ _ t R hR y f hy hf hODE
    obtain ⟨C,δ,hC,hδ,hb⟩ := horder E t R hR y (fun s x=>f (s,x)) hy (by simpa using hf) hODE
    exact ⟨C,δ,hC,hδ,fun h hh hhd => by rw [← hstep]; exact hb h hh hhd⟩
  have hL := global_shifted_order_local A (2*k+1) hG
  refine ⟨A,hr,he,hL,finite_order_implies_smooth _ _ hL,?_⟩
  intro hbad
  let F := fun p : ℝ × RKPartAHistory.RKStageSpace 2 => RKPartAHistory.triangularPartAField k p.1 p.2
  let y := RKPartAHistory.triangularPartAExact k
  obtain ⟨C,δ,hC,hδ,hb⟩ := hbad (RKPartAHistory.RKStageSpace 2) F y 0
    (fun m=>(triangular_data_smooth k m).contDiffAt) (Filter.Eventually.of_forall hsolve)
  apply RKPartAHistory.partA_triangular_no_order_above k T hdef
  refine ⟨C,δ/2,hC.le,by positivity,?_⟩
  intro h hh hhd
  have hb' := hb h hh (hhd.trans_lt (by linarith))
  rw [← hstep] at hb'
  simpa [F,y,hzero,show 2*k+1+1+1=2*k+3 by omega] using hb'

end
end RKFullPaper
#print axioms RKFullPaper.partA_full_original
