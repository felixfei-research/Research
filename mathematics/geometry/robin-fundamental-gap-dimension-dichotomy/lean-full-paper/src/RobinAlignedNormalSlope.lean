import RobinAlignedSurfaceLower
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 800000
theorem planar_covector_unit_cart (N : Point 2→L[ℝ]ℝ) (hN : ‖N‖=1) :
    (N (planeCart 1 0))^2+(N (planeCart 0 1))^2=1 := by
  have h0 : planeCart 1 0=EuclideanSpace.single (0:Fin 2) 1 := by
    ext i
    fin_cases i <;> simp [planeCart,euclideanCoordinates,EuclideanSpace.single_apply]
  have h1 : planeCart 0 1=EuclideanSpace.single (1:Fin 2) 1 := by
    ext i
    fin_cases i <;> simp [planeCart,euclideanCoordinates,EuclideanSpace.single_apply]
  rw [h0,h1,steklov_linear_gradient_norm N,hN,one_pow]
theorem aligned_graph_normal_relation (K : DiameterAlignedBody) {x q : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (f : ℝ→ℝ) (hf : HasDerivAt f q x) (N : Point 2→L[ℝ]ℝ)
    (hF : ∀ t∈Ioo (0:ℝ) 1,planeCart t (f t)∈K.carrier)
    (hS : ∀ z∈K.carrier,N (z-planeCart x (f x))≤0) :
    N (planeCart 1 0)+q*N (planeCart 0 1)=0 := by
  let g:=fun t=>(t-x)*N (planeCart 1 0)+(f t-f x)*N (planeCart 0 1)
  have hD : HasDerivAt g (N (planeCart 1 0)+q*N (planeCart 0 1)) x := by
    simpa [g] using (((hasDerivAt_id x).sub_const x).mul_const (N (planeCart 1 0))).add
      ((hf.sub_const (f x)).mul_const (N (planeCart 0 1)))
  have hM : IsLocalMax g x := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have H:=hS (planeCart t (f t)) (hF t ht)
    rw [planar_covector_cart_sub] at H
    simpa [g] using H
  exact hM.hasDerivAt_eq_zero hD
theorem planar_graph_normal_abs (N : Point 2→L[ℝ]ℝ) (hN : ‖N‖=1) (q : ℝ)
    (h : N (planeCart 1 0)+q*N (planeCart 0 1)=0) :
    |N (planeCart 0 1)| *(Real.sqrt (1+q^2))=1 := by
  have H:=planar_covector_unit_cart N hN
  have he : N (planeCart 1 0)= -(q*N (planeCart 0 1)):=by linarith
  rw [he] at H
  have hSq:=Real.sq_sqrt (show 0≤1+q^2 by positivity)
  apply (sq_eq_sq₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) zero_le_one).mp
  rw [mul_pow,sq_abs,hSq,one_pow]
  nlinarith [H]
theorem aligned_roof_normal_slope (K : DiameterAlignedBody) {x q : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (hf : HasDerivAt K.roof q x) (N : Point 2→L[ℝ]ℝ) (hN : ‖N‖=1)
    (hS : ∀ z∈K.carrier,N (z-planeCart x (K.roof x))≤0) :
    N (planeCart 0 1)*Real.sqrt (1+q^2)=1 := by
  have H:=aligned_graph_normal_relation K hx K.roof hf N (fun t ht=>K.roof_mem ⟨ht.1.le,ht.2.le⟩) hS
  simpa only [abs_of_pos (aligned_roof_normal_pos K hx N hN hS)] using planar_graph_normal_abs N hN q H
theorem aligned_floor_normal_slope (K : DiameterAlignedBody) {x q : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (hf : HasDerivAt K.floor q x) (N : Point 2→L[ℝ]ℝ) (hN : ‖N‖=1)
    (hS : ∀ z∈K.carrier,N (z-planeCart x (K.floor x))≤0) :
    (-N (planeCart 0 1))*Real.sqrt (1+q^2)=1 := by
  have H:=aligned_graph_normal_relation K hx K.floor hf N (fun t ht=>K.floor_mem ⟨ht.1.le,ht.2.le⟩) hS
  simpa only [abs_of_neg (aligned_floor_normal_neg K hx N hN hS)] using planar_graph_normal_abs N hN q H
#print axioms planar_covector_unit_cart
#print axioms aligned_graph_normal_relation
#print axioms planar_graph_normal_abs
#print axioms aligned_roof_normal_slope
#print axioms aligned_floor_normal_slope
end RobinFull
