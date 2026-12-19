import MakExtendedDeletion
open scoped InnerProductSpace
open WiredTransfer
namespace MakWindow
variable {V E F : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq F]

theorem resolvent_add (N : Network V E) (ε : ℝ) (x y : L2 V) :
    vertexResolvent N ε (x+y) = vertexResolvent N ε x + vertexResolvent N ε y := by
  unfold vertexResolvent vertexLifted
  rw [smul_add, show WithLp.toLp 2 ((√ε)⁻¹ • x + (√ε)⁻¹ • y, (0 : L2 E)) =
    WithLp.toLp 2 ((√ε)⁻¹ • x, (0 : L2 E)) +
      WithLp.toLp 2 ((√ε)⁻¹ • y, (0 : L2 E)) from by
        rw [← WithLp.toLp_add]; simp, map_add]
  exact smul_add _ _ _

theorem resolvent_smul (N : Network V E) (ε c : ℝ) (x : L2 V) :
    vertexResolvent N ε (c • x) = c • vertexResolvent N ε x := by
  unfold vertexResolvent vertexLifted
  rw [smul_comm (√ε)⁻¹ c]
  rw [show WithLp.toLp 2 (c • (√ε)⁻¹ • x, (0 : L2 E)) =
    c • WithLp.toLp 2 ((√ε)⁻¹ • x, (0 : L2 E)) from by
      rw [← WithLp.toLp_smul]; simp, map_smul]
  exact smul_comm _ _ _

noncomputable def deleteBilin (N : Network V E) (M : Network V F) (ε : ℝ) (x y : L2 V) : ℝ :=
  ⟪x,vertexResolvent N ε y⟫_ℝ-⟪x,vertexResolvent (unionNetwork N M) ε y⟫_ℝ

theorem deleteBilin_cs (N : Network V E) (M : Network V F) {ε : ℝ} (hε : 0<ε)
    (x y : L2 V) : deleteBilin N M ε x y ^ 2 ≤
      deleteBilin N M ε x x * deleteBilin N M ε y y := by
  let a := deleteBilin N M ε x x
  let b := deleteBilin N M ε x y
  let c := deleteBilin N M ε y y
  have ha : 0≤a := (physical_resolvent_deletion N M hε x).1
  have hc : 0≤c := (physical_resolvent_deletion N M hε y).1
  have hpoly (t : ℝ) : 0≤ a+2*b*t+c*t^2 := by
    have h := (physical_resolvent_deletion N M hε (x+t•y)).1
    unfold a b c deleteBilin
    simp only [resolvent_add,resolvent_smul,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right] at h
    rw [resolvent_symm N hε y x, resolvent_symm (unionNetwork N M) hε y x] at h
    linarith
  change b^2 ≤ a*c
  by_cases h0 : c=0
  · have hb : b=0 := by
      by_contra hn
      have h := hpoly (-(a+1)/(2*b))
      rw [h0,zero_mul, add_zero] at h
      have hE : 2*b*(-(a+1)/(2*b)) = -(a+1) := by field_simp
      linarith
    simp [h0,hb]
  · have h := hpoly (-b/c)
    have hpos : 0 < c := lt_of_le_of_ne hc (Ne.symm h0)
    have hh := mul_nonneg h hpos.le
    have hE : (a+2*b*(-b/c)+c*(-b/c)^2)*c = a*c-b^2 := by field_simp <;> ring
    linarith

end MakWindow
