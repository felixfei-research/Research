import RKClassicalSmoothSemantics
open Filter Set Metric
open scoped Topology BigOperators
namespace RKFullPaper
open RKUniform

def GlobalShiftedOrder {n} (A : Tableau n) (p : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (t R : ℝ), 0<R → ∀ (y : ℝ → E) (f : ℝ × E → E),
    ContDiff ℝ p y → ContDiff ℝ (p+1 : ℕ) f →
    (∀ τ ∈ Icc (0:ℝ) R, HasDerivAt y (f (t+τ,y τ)) τ) →
    ∃ C δ : ℝ, 0≤C ∧ 0<δ ∧ ∀ h : ℝ, 0<h → h≤δ →
      ‖step A t h (y 0) (fun s x => f (s,x)) - y h‖ ≤ C*h^(p+1)

theorem global_shifted_order_local {n} (A : Tableau n) (p : ℕ) (hGlobal : GlobalShiftedOrder A p) :
    ActualOrderAtLeast A p := by
  intro E _ _ _ f y t hf hODE
  have hy := local_solution_smooth f y t p (hf.of_le (by exact_mod_cast Nat.le_succ p)) hODE
  obtain ⟨F,hF,hFeq⟩ := smooth_local_extend_product f t (y t) (p+1) hf
  let z := fun h : ℝ => y (t+h)
  have hz : ContDiffAt ℝ p z 0 := by
    have hA : ContDiffAt ℝ p (fun h : ℝ => t+h) 0 := by fun_prop
    have hy' : ContDiffAt ℝ p y (t+(0:ℝ)) := by simpa using hy
    exact hy'.comp 0 hA
  obtain ⟨Z,hZ,hZeq⟩ := smooth_local_extend z 0 p hz
  have hZ0 : Z 0 = y t := by simpa [z] using mem_of_mem_nhds hZeq
  have hZopen : ∀ᶠ h in 𝓝 0, Z =ᶠ[𝓝 h] z := hZeq.eventuallyEq_nhds
  have hzODE : ∀ᶠ h in 𝓝 0, HasDerivAt z (f (t+h,z h)) h := by
    have hcont : ContinuousAt (fun h : ℝ => t+h) 0 := by fun_prop
    have ht : Tendsto (fun h : ℝ => t+h) (𝓝 0) (𝓝 t) := by simpa [ContinuousAt] using hcont
    filter_upwards [ht hODE] with h hh
    change HasDerivAt y (f (t+h,y (t+h))) (t+h) at hh
    have hder : HasDerivAt (fun s : ℝ => t+s) 1 h := by simpa using (hasDerivAt_id h).const_add t
    simpa [z,Function.comp_def] using hh.scomp h hder
  have hp : ContinuousAt (fun h : ℝ => (t+h,z h)) 0 := (by fun_prop : ContinuousAt (fun h : ℝ=>t+h) 0).prodMk hz.continuousAt
  have hp' : Tendsto (fun h : ℝ => (t+h,z h)) (𝓝 0) (𝓝 (t,y t)) := by simpa [ContinuousAt,z] using hp
  have hActual : ∀ᶠ h in 𝓝 0, HasDerivAt Z (F (t+h,Z h)) h := by
    filter_upwards [hZopen, hZeq, hzODE, hFeq.comp_tendsto hp'] with h hlocal heq hder hfield
    have hnew := hder.congr_of_eventuallyEq hlocal
    rw [heq]
    change F (t+h,z h) = f (t+h,z h) at hfield
    rwa [hfield]
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hActual
  let R := r/2
  have hRpos : 0<R := by positivity
  have hRode : ∀ τ∈Icc (0:ℝ) R, HasDerivAt Z (F (t+τ,Z τ)) τ := by
    intro τ hτ
    apply hR
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hτ.1]
    dsimp [R] at hτ
    linarith [hτ.2]
  obtain ⟨C,δ,hC,hδ,hb⟩ := hGlobal E t R hRpos Z F hZ hF hRode
  have hStep := generic_step_eventually_eq A t (y t) (fun s x=>f (s,x)) (fun s x=>F (s,x)) hf.continuousAt hFeq
  obtain ⟨r',hr',hR'⟩ := Metric.mem_nhds_iff.mp (hStep.and hZeq)
  refine ⟨C+1,min δ (r'/2),by linarith,lt_min hδ (by positivity),?_⟩
  intro h hh hhδ
  have hBall : h∈ball (0:ℝ) r' := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hh]
    linarith [hhδ.trans_le (min_le_right δ (r'/2))]
  obtain ⟨hs,hz'⟩ := hR' hBall
  change step A t h (y t) (fun s x=>F (s,x)) = step A t h (y t) (fun s x=>f (s,x)) at hs
  change Z h = y (t+h) at hz'
  rw [← hs, ← hz']
  have hh' := hb h hh (hhδ.trans_le (min_le_left δ (r'/2))).le
  rw [hZ0] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end RKFullPaper
#print axioms RKFullPaper.global_shifted_order_local
