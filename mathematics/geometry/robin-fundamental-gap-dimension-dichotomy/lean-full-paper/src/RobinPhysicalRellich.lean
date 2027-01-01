import RobinMollifyWeakStrong
import RobinGraphMollifyGap

noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology NNReal InnerProductSpace
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 3000000

def H1Mass (K : Region dim) : H1 K→L[ℝ] BulkL2 K.carrier :=
  (massMap K.carrier).comp (H1 K).subtypeL

theorem graph_mass_le (K : Region dim) (u : H1 K) : ‖H1Mass K u‖≤‖u‖ := by
  have H := bulk_graph_norm_sq K.carrier u.val
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖massMap K.carrier u.val‖^2≤‖u.val‖^2
  nlinarith only [H,Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin dim))) => sq_nonneg ‖partialMap K.carrier i u.val‖)]

theorem H1_weak_mass_strong (K : Region dim) (u : ℕ→H1 K) (v : H1 K)
    (M : ℝ) (hM : ∀ n,‖u n‖≤M) (hv : ‖v‖≤M)
    (hw : ∀ L : H1 K→L[ℝ]ℝ,Tendsto (fun n=>L (u n)) atTop (𝓝 (L v))) :
    Tendsto (fun n => H1Mass K (u n)) atTop (𝓝 (H1Mass K v)) := by
  obtain ⟨c,hc⟩ := K.nonempty
  obtain ⟨R,hR,hRadius⟩ := region_radius_bound K c
  let C : ℝ := 1+R^2*2^dim+2^dim
  have hC : 0<C := by dsimp [C]; positivity
  have hC1 : R^2*2^dim ≤ C^2 := by
    dsimp [C]
    nlinarith [mul_nonneg (sq_nonneg R) (pow_nonneg (by norm_num : (0:ℝ)≤2) dim),
      pow_nonneg (by norm_num : (0:ℝ)≤2) dim]
  have hC2 : (2:ℝ)^dim ≤ C^2 := by
    dsimp [C]
    nlinarith [mul_nonneg (sq_nonneg R) (pow_nonneg (by norm_num : (0:ℝ)≤2) dim),
      pow_nonneg (by norm_num : (0:ℝ)≤2) dim]
  have hM0 := (norm_nonneg _).trans hv
  apply Metric.tendsto_atTop.mpr
  intro η hη
  let δ := min (1/4:ℝ) (η/(100*C*(M+1)))
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ≤1/4 := min_le_left _ _
  have hδM : (100*C*(M+1))*δ ≤ η := by
    have H := (le_div_iff₀ (show 0<100*C*(M+1) by positivity)).mp (min_le_right (1/4:ℝ) (η/(100*C*(M+1))))
    dsimp [δ]
    nlinarith only [H]
  have hδη : 2*C*δ*M < η/4 := by
    nlinarith only [hδM,mul_nonneg hC.le hδ.le,hη]
  let s:=1-δ
  have hs : 1/2≤s := by dsimp [s];linarith
  have hs0 : 0<s := by linarith
  have hs1 : s<1 := by dsimp [s];linarith
  obtain ⟨e,he,hMargin⟩ := dilation_ball_margin K hc hs0 hs1
  let ε:=min e δ
  have hε : 0<ε := lt_min he hδ
  have hεδ : ε≤δ := min_le_right _ _
  have hMargin' (z : Point dim) (hz : z∈closure K.carrier) :
      closedBall (dilation c s z) ε⊆K.carrier :=
    (closedBall_subset_closedBall (min_le_left e δ)).trans (hMargin z hz)
  let T:=dilationOp K hc hs0 hs1
  let A:=robinMollOp K ε hε
  let m:=H1Mass K
  have hW : ∀ L : BulkL2 K.carrier→L[ℝ]ℝ,Tendsto (fun n=>L (m (u n))) atTop (𝓝 (L (m v))) :=
    fun L=>hw (L.comp m)
  have H := robin_mollOp_weak_strong K ε hε (fun n=>m (u n)) (m v) M
    (fun n=>(graph_mass_le K _).trans (hM n)) ((graph_mass_le K _).trans hv) hW
  have HT := T.continuous.continuousAt.tendsto.comp H
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp HT (η/2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  let w:=u n-v
  have hWn : ‖w‖≤2*M := (norm_sub_le _ _).trans (by linarith [hM n,hv])
  have hG : (∑ i : Fin dim, ‖partialMap K.carrier i w.val‖^2)≤4*M^2 := by
    have H := bulk_graph_norm_sq K.carrier w.val
    have H' := pow_le_pow_left₀ (norm_nonneg _) hWn 2
    change ‖w.val‖^2≤(2*M)^2 at H'
    nlinarith only [H,H',sq_nonneg ‖massMap K.carrier w.val‖]
  have hD : ‖m w-T (m w)‖≤2*C*δ*M := by
    have H := graph_dilation_gap K hc hR hRadius hs hs1 w
    change ‖m w-T (m w)‖^2≤R^2*2^dim*(1-s)^2*(∑ i : Fin dim, ‖partialMap K.carrier i w.val‖^2) at H
    apply le_of_sq_le_sq _ (by positivity)
    have H' := H.trans (mul_le_mul_of_nonneg_left hG (by positivity : 0≤R^2*2^dim*(1-s)^2))
    have heq : 1-s=δ := by dsimp [s];ring
    rw [heq] at H'
    calc
      _ ≤ R^2*2^dim*δ^2*(4*M^2) := H'
      _ ≤ C^2*δ^2*(4*M^2) := by gcongr
      _ = _ := by ring
  have hA : ‖T (m w)-T (A (m w))‖≤2*C*δ*M := by
    have H := graph_mollify_gap K hc hs hs1 hε hMargin' w
    change ‖T (m w)-T (A (m w))‖^2≤2^dim*ε^2*(∑ i : Fin dim, ‖partialMap K.carrier i w.val‖^2) at H
    apply le_of_sq_le_sq _ (by positivity)
    have H' := H.trans (mul_le_mul_of_nonneg_left hG (by positivity : 0≤(2:ℝ)^dim*ε^2))
    calc
      _ ≤ 2^dim*ε^2*(4*M^2) := H'
      _ ≤ C^2*δ^2*(4*M^2) := by gcongr
      _ = _ := by ring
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

#print axioms graph_mass_le
#print axioms H1_weak_mass_strong
end RobinFull
