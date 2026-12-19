import CHKPlanarWedgeDistance
open WithLp Set
namespace CHKClock

private theorem convex3_lower {a b c A B C K : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a+b+c=1)
    (hA : K≤A) (hB : K≤B) (hC : K≤C) : K≤a*A+b*B+c*C := by
  nlinarith [mul_le_mul_of_nonneg_left hA ha,mul_le_mul_of_nonneg_left hB hb,
    mul_le_mul_of_nonneg_left hC hc,congrArg (fun x : ℝ => x*K) h]

def WedgeNear (s t : ℝ) (x y : ℕ) : Prop :=
  ‖wedgePoint x y‖≤‖wedgePoint s t‖+1 ∧ ‖wedgePoint s t‖≤‖wedgePoint x y‖+1

theorem wedge_interp_faces (u : ConeNode 2→ℝ) {s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    ∃ (v w z : WedgeVertex) (a b c : ℝ), 0≤a ∧ 0≤b ∧ 0≤c ∧ a+b+c=1 ∧
      WedgeNear s t v.1 v.2 ∧ WedgeNear s t w.1 w.2 ∧ WedgeNear s t z.1 z.2 ∧
      wedgeInterpolant u s t = a*u (pairAsNode v)+b*u (pairAsNode w)+c*u (pairAsNode z) := by
  let x := ⌊s⌋₊
  let y := ⌊t⌋₊
  let σ := s-(x:ℝ)
  let τ := t-(y:ℝ)
  have hσ : 0≤σ := sub_nonneg.2 (Nat.floor_le hs)
  have hτ : 0≤τ := sub_nonneg.2 (Nat.floor_le ht)
  have hσ' : σ≤1 := by dsimp [σ,x]; linarith [Nat.lt_floor_add_one s]
  have hτ' : τ≤1 := by dsimp [τ,y]; linarith [Nat.lt_floor_add_one t]
  have hx : s-((x+1:ℕ):ℝ)=σ-1 := by dsimp [σ]; push_cast; ring
  have hy : t-((y+1:ℕ):ℝ)=τ-1 := by dsimp [τ]; push_cast; ring
  obtain ⟨a,b,c,ha,hb,hc,hS,h⟩ := interp_uses_convex_face u hs ht
  change (σ+τ≤1 ∧ _) ∨ (1<σ+τ ∧ _) at h
  rcases h with ⟨h,hI⟩ | ⟨h,hI⟩
  · have ⟨h1,h2,h3⟩ := upper_face_distances hσ hτ h
    refine ⟨(x,y),(x+1,y),(x,y+1),a,b,c,ha,hb,hc,hS,node_radius_near h1,?_,?_,hI⟩
    · apply node_radius_near; rw [hx]; exact h2
    · apply node_radius_near; rw [hy]; exact h3
  · have ⟨h1,h2,h3⟩ := lower_face_distances hσ' hτ' h.le
    refine ⟨(x+1,y+1),(x,y+1),(x+1,y),a,b,c,ha,hb,hc,hS,?_,?_,?_,hI⟩
    · apply node_radius_near; rw [hx,hy]; exact h1
    · apply node_radius_near; rw [hy]; exact h2
    · apply node_radius_near; rw [hx]; exact h3

theorem wedge_inner_lower {u : ConeNode 2→ℝ} {R s t : ℝ} (hu : grounded R u)
    (hf : coneEnergy u ≠ ⊤) (hs : 0≤s) (ht : 0≤t) (hclose : ‖wedgePoint s t‖≤2) :
    1-6*Real.sqrt (coneEnergy u).toReal ≤ wedgeInterpolant u s t := by
  have hnear (v : WedgeVertex) (h : WedgeNear s t v.1 v.2) :
      1-6*Real.sqrt (coneEnergy u).toReal ≤ u (pairAsNode v) := by
    have hN : ‖wedgePoint v.1 v.2‖≤3 := by linarith [h.1]
    have h2 := sq_le_sq' (show -3≤‖wedgePoint v.1 v.2‖ by linarith [norm_nonneg (wedgePoint v.1 v.2)]) hN
    rw [point_node_square] at h2
    have hh := (abs_le.mp (near_origin_vertices u hf v.1 v.2 (by norm_num at h2; exact h2))).1
    rw [hu.1] at hh
    change 1 - 6*Real.sqrt (coneEnergy u).toReal ≤ u (pairNode v.1 v.2)
    linarith
  obtain ⟨v,w,z,a,b,c,ha,hb,hc,hab,hv,hw,hz,he⟩ := wedge_interp_faces u hs ht
  rw [he]
  exact convex3_lower ha hb hc hab (hnear _ hv) (hnear _ hw) (hnear _ hz)

theorem wedge_outer_zero {u : ConeNode 2→ℝ} {R s t : ℝ} (hu : grounded R u) (hR : 0≤R)
    (hs : 0≤s) (ht : 0≤t) (hfar : R+1≤‖wedgePoint s t‖) :
    wedgeInterpolant u s t = 0 := by
  have hnear (v : WedgeVertex) (h : WedgeNear s t v.1 v.2) : u (pairAsNode v) = 0 := by
    apply hu.2
    have hN : R≤‖wedgePoint v.1 v.2‖ := by linarith [h.2]
    rw [pairAsNode,← point_node_square]
    exact pow_le_pow_left₀ hR hN _
  obtain ⟨v,w,z,a,b,c,ha,hb,hc,hab,hv,hw,hz,he⟩ := wedge_interp_faces u hs ht
  simp [he,hnear _ hv,hnear _ hw,hnear _ hz]

noncomputable def wedgeAngle := Real.pi/3

noncomputable def rayS (r φ : ℝ) := r*(Real.cos φ-Real.sin φ/Real.sqrt 3)
noncomputable def rayT (r φ : ℝ) := 2*r*Real.sin φ/Real.sqrt 3

theorem wedge_ray_geometry {r φ : ℝ} (hr : 0≤r) (hφ : φ∈Icc 0 wedgeAngle) :
    0≤rayS r φ ∧ 0≤rayT r φ ∧ ‖wedgePoint (rayS r φ) (rayT r φ)‖ = r := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hθ1 : 0≤wedgeAngle-φ := sub_nonneg.2 hφ.2
  have hθ2 : wedgeAngle-φ≤Real.pi := by unfold wedgeAngle; linarith [Real.pi_pos,hφ.1]
  have htr := Real.sin_nonneg_of_nonneg_of_le_pi hθ1 hθ2
  rw [wedgeAngle,Real.sin_sub,Real.sin_pi_div_three,Real.cos_pi_div_three] at htr
  have hsc : 0≤Real.cos φ-Real.sin φ/Real.sqrt 3 := by
    apply (le_sub_iff_add_le).2
    rw [zero_add,div_le_iff₀ h3]
    linarith
  have hsin : 0≤Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1
    (hφ.2.trans (by unfold wedgeAngle; linarith [Real.pi_pos]))
  refine ⟨mul_nonneg hr hsc,by unfold rayT; positivity,?_⟩
  have he : wedgePoint (rayS r φ) (rayT r φ)=
      WithLp.toLp 2 (![r*Real.cos φ,r*Real.sin φ] : Fin 2→ℝ) := by
    ext i
    fin_cases i <;> simp [wedgePoint,rayS,rayT] <;> field_simp <;> ring
  rw [he]
  apply le_antisymm <;> apply le_of_sq_le_sq <;> try positivity
  all_goals
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs,sq_abs]
    nlinarith only [congrArg (fun x : ℝ => r^2*x) (Real.sin_sq_add_cos_sq φ)]

noncomputable def rayInterp (u : ConeNode 2→ℝ) (φ r : ℝ) :=
    wedgeInterpolant u (rayS r φ) (rayT r φ)

theorem ray_inner_outer {u : ConeNode 2→ℝ} {R φ : ℝ} (hu : grounded R u)
    (hf : coneEnergy u ≠ ⊤) (hR : 0≤R) (hφ : φ∈Icc 0 wedgeAngle) :
    1-6*Real.sqrt (coneEnergy u).toReal ≤ rayInterp u φ 2 ∧
      rayInterp u φ (R+1)=0 := by
  obtain ⟨h1,h2,h3⟩ := wedge_ray_geometry (show 0≤(2:ℝ) by norm_num) hφ
  obtain ⟨h4,h5,h6⟩ := wedge_ray_geometry (show 0≤R+1 by positivity) hφ
  exact ⟨wedge_inner_lower hu hf h1 h2 h3.le,wedge_outer_zero hu hR h4 h5 h6.ge⟩
end CHKClock
