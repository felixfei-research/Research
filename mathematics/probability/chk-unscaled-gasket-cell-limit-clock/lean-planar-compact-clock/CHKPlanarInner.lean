import CHKPlanarEnergyIdentity
open scoped ENNReal
namespace CHKClock
theorem pairNode_radial (x y : ℕ) :
    radialSq (pairNode x y) = (x:ℝ)^2+(y:ℝ)^2+(x:ℝ)*y := by
  have hzero : (0:ConeNode 2)=pairNode 0 0 := by
    ext i; fin_cases i <;> rfl
  unfold radialSq
  rw [hzero,pairNode_displacement]
  norm_num

theorem step_square_le_energy (u : ConeNode 2→ℝ) (i : Fin 3×WedgeVertex)
    (hf : coneEnergy u ≠ ⊤) :
    (u (pairAsNode (edgeVertices i).1)-u (pairAsNode (edgeVertices i).2))^2 ≤ (coneEnergy u).toReal := by
  have h := ENNReal.le_tsum (f := fun j : Fin 3×WedgeVertex => planarEdgeSquare u (edgeVertices j)) i
  rw [← planar_cone_energy] at h
  have hx := (ENNReal.toReal_mono hf h)
  simpa [planarEdgeSquare,ENNReal.toReal_ofReal (sq_nonneg _)] using hx

theorem vertex_inner_trace (u : ConeNode 2→ℝ) (hf : coneEnergy u ≠ ⊤) (x y : ℕ) :
    |u (pairNode x y)-u 0| ≤ ((x:ℝ)+(y:ℝ))*Real.sqrt (coneEnergy u).toReal := by
  let C := Real.sqrt (coneEnergy u).toReal
  have step (i : Fin 3×WedgeVertex) :
      |u (pairAsNode (edgeVertices i).1)-u (pairAsNode (edgeVertices i).2)|≤C := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt ENNReal.toReal_nonneg]
    exact step_square_le_energy u i hf
  have hx (n : ℕ) : |u (pairNode n 0)-u 0| ≤ (n:ℝ)*C := by
    induction n with
    | zero =>
      have hzero : (0:ConeNode 2)=pairNode 0 0 := by ext i; fin_cases i <;> rfl
      simp [← hzero]
    | succ n ih =>
      have ha := step (⟨0,(n,0)⟩ : Fin 3×WedgeVertex)
      change |u (pairNode n 0)-u (pairNode (n+1) 0)| ≤ C at ha
      rw [abs_sub_comm] at ha
      calc
        _ ≤ |u (pairNode (n+1) 0)-u (pairNode n 0)|+|u (pairNode n 0)-u 0| :=
          abs_sub_le _ _ _
        _ ≤ _ := by push_cast; linarith
  induction y with
  | zero => simpa using hx x
  | succ y ih =>
    have ha := step (⟨1,(x,y)⟩ : Fin 3×WedgeVertex)
    change |u (pairNode x y)-u (pairNode x (y+1))| ≤ C at ha
    rw [abs_sub_comm] at ha
    calc
      _ ≤ |u (pairNode x (y+1))-u (pairNode x y)|+|u (pairNode x y)-u 0| := abs_sub_le _ _ _
      _ ≤ _ := by push_cast; change _ ≤ ((x:ℝ)+((y:ℝ)+1))*C; linarith

theorem near_origin_vertices (u : ConeNode 2→ℝ) (hf : coneEnergy u ≠ ⊤)
    (x y : ℕ) (hr : radialSq (pairNode x y)≤9) :
    |u (pairNode x y)-u 0| ≤ 6*Real.sqrt (coneEnergy u).toReal := by
  rw [pairNode_radial] at hr
  have hxy : 0≤(x:ℝ)*(y:ℝ) := by positivity
  have hx : (x:ℝ)≤3 := le_of_sq_le_sq (by nlinarith only [hr,hxy,sq_nonneg (y:ℝ)]) (by norm_num)
  have hy : (y:ℝ)≤3 := le_of_sq_le_sq (by nlinarith only [hr,hxy,sq_nonneg (x:ℝ)]) (by norm_num)
  exact (vertex_inner_trace u hf x y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
end CHKClock
