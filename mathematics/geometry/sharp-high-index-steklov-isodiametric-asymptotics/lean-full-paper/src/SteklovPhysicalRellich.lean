import SteklovMollifyWeakStrong
noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology NNReal InnerProductSpace
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000
def steklovH1Mass (K : DiameterAlignedBody) : steklovH1 K→L[ℝ] SteklovBulkL2 K :=
  (steklovMassMap K).comp (steklovH1 K).subtypeL
def steklovH1Trace (K : DiameterAlignedBody) : steklovH1 K→L[ℝ] SteklovTraceL2 K :=
  (steklovTraceMap K).comp (steklovH1 K).subtypeL

theorem steklov_graph_mass_le (K : DiameterAlignedBody) (u : steklovH1 K) :
    ‖steklovH1Mass K u‖≤‖u‖ := by
  have H:=steklov_graph_norm_identity K u.val
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖steklovMassMap K u.val‖^2≤‖u.val‖^2
  nlinarith [sq_nonneg ‖steklovDxMap K u.val‖,sq_nonneg ‖steklovDyMap K u.val‖,sq_nonneg ‖steklovTraceMap K u.val‖]

theorem steklov_H1_weak_mass_strong (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (u : ℕ→steklovH1 K) (v : steklovH1 K)
    (M : ℝ) (hM : ∀ n,‖u n‖≤M) (hv : ‖v‖≤M)
    (hw : ∀ L : steklovH1 K→L[ℝ]ℝ,Tendsto (fun n=>L (u n)) atTop (𝓝 (L v))) :
    Tendsto (fun n=>steklovH1Mass K (u n)) atTop (𝓝 (steklovH1Mass K v)) := by
  have hM0 := (norm_nonneg _).trans hv
  apply Metric.tendsto_atTop.mpr
  intro η hη
  let δ:=min (1/4:ℝ) (η/(100*(M+1)))
  have hδ : 0<δ:=lt_min (by norm_num) (by positivity)
  have hδ4 : δ≤1/4:=min_le_left _ _
  have hδM : 100*δ*(M+1)≤η := by
    have H := (le_div_iff₀ (show 0<100*(M+1) by positivity)).mp (min_le_right (1/4:ℝ) (η/(100*(M+1))))
    nlinarith only [H]
  have hδη : 6*δ*M<η/4 := by
    nlinarith [mul_nonneg hδ.le hM0]
  let s:=1-δ
  have hs : 1/2≤s:=by dsimp [s];linarith
  have hs0 : 0<s:=by linarith
  have hs1 : s<1:=by dsimp [s];linarith
  obtain ⟨e,he,hMargin⟩:=steklov_dilation_ball_margin K hc hs0 hs1
  let ε:=min e δ
  have hε : 0<ε:=lt_min he hδ
  have hεδ : ε≤δ:=min_le_right _ _
  have hMargin' (z : Plane) (hz : z∈K.carrier) : closedBall (steklovDilation c s z) ε⊆interior K.carrier :=
    (closedBall_subset_closedBall (min_le_left e δ)).trans (hMargin z hz)
  let T:=steklovDilationOp K hc hs0 hs1
  let A:=steklovMollOp K ε hε
  let m:=steklovH1Mass K
  have hW : ∀ L : SteklovBulkL2 K→L[ℝ]ℝ,Tendsto (fun n=>L (m (u n))) atTop (𝓝 (L (m v))) :=
    fun L=>hw (L.comp m)
  have H:=steklov_mollOp_weak_strong K ε hε (fun n=>m (u n)) (m v) M
    (fun n=>(steklov_graph_mass_le K _).trans (hM n)) ((steklov_graph_mass_le K _).trans hv) hW
  have HT := T.continuous.continuousAt.tendsto.comp H
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp HT (η/2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  let w:=u n-v
  have hWn : ‖w‖≤2*M := (norm_sub_le _ _).trans (by linarith [hM n,hv])
  have hG : ‖steklovDxMap K w.val‖^2+‖steklovDyMap K w.val‖^2≤4*M^2 := by
    have H:=steklov_graph_norm_identity K w.val
    have H' := pow_le_pow_left₀ (norm_nonneg _) hWn 2
    change ‖w.val‖^2≤(2*M)^2 at H'
    nlinarith [sq_nonneg ‖steklovMassMap K w.val‖,sq_nonneg ‖steklovTraceMap K w.val‖]
  have hD : ‖m w-T (m w)‖≤6*δ*M := by
    have H:=steklov_graph_dilation_gap K hc hs hs1 w
    change ‖m w-T (m w)‖^2≤8*(1-s)^2*(‖steklovDxMap K w.val‖^2+‖steklovDyMap K w.val‖^2) at H
    apply le_of_sq_le_sq _ (by positivity)
    have H' := H.trans (mul_le_mul_of_nonneg_left hG (by positivity : 0≤8*(1-s)^2))
    have heq : 1-s=δ := by dsimp [s];ring
    rw [heq] at H'
    nlinarith only [H',sq_nonneg (δ*M)]
  have hA : ‖T (m w)-T (A (m w))‖≤6*δ*M := by
    have H:=steklov_graph_mollify_gap K hc hs hs1 hε hMargin' w
    change ‖T (m w)-T (A (m w))‖^2≤8*ε^2*(‖steklovDxMap K w.val‖^2+‖steklovDyMap K w.val‖^2) at H
    apply le_of_sq_le_sq _ (by positivity)
    have H' := H.trans (mul_le_mul_of_nonneg_left hG (by positivity : 0≤8*ε^2))
    have H'' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le hεδ 2) (sq_nonneg M)
    nlinarith only [H',H'',sq_nonneg (δ*M)]
  have hWsmall : ‖T (A (m w))‖<η/2 := by
    dsimp [w]
    rw [map_sub,map_sub,map_sub]
    exact hN n hn
  rw [dist_eq_norm,←map_sub]
  change ‖m w‖<η
  calc
    ‖m w‖ = ‖(m w-T (m w))+(T (m w)-T (A (m w)))+T (A (m w))‖ := by congr 1;abel
    _ ≤ ‖m w-T (m w)‖+‖T (m w)-T (A (m w))‖+‖T (A (m w))‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ < η := by linarith
#print axioms steklov_graph_mass_le
#print axioms steklov_H1_weak_mass_strong
end SharpSteklov
