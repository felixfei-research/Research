import CDBipFace

open Set Filter
open scoped Topology
noncomputable section
namespace CDBipartite

def Coord (sx sy sz u v t : ℝ) : ℝ×ℝ×ℝ :=
  (signedSqrt sx u t,signedSqrt sy v t,signedSqrt sz (-u-v) t)

theorem Base.along_differentiable (p : Base) (sx sy sz u v : ℝ) :
    DifferentiableAt ℝ (fun s=>p.val (signedSqrt sx u s) (signedSqrt sy v s)
      (signedSqrt sz (-u-v) s)) 0 := by
  unfold Base.val
  have hx := (signedSqrt_deriv sx u).differentiableAt
  have hy := (signedSqrt_deriv sy v).differentiableAt
  have hz := (signedSqrt_deriv sz (-u-v)).differentiableAt
  fun_prop

theorem Coeff.jet_equation (p : Coeff) (hN : p.nonnegative) (hc : p.c=⟨0,0,0,0,0,0,0⟩)
    (sx sy sz : ℝ) (hx : sx^2=1) (hy : sy^2=1) (hz : sz^2=1)
    (hh : sx=-1 ∨ sy=-1 ∨ sz=-1)
    (hh2 : sx=-1 ∧ sy=-1 ∨ sx=-1 ∧ sz=-1 ∨ sy=-1 ∧ sz=-1 ∨ sx+sy+sz=1)
    (u v : ℝ) :
    u*p.b.val sx sy sz+v*p.e.val sx sy sz=0 := by
  let X := signedSqrt sx u
  let Y := signedSqrt sy v
  let Z := signedSqrt sz (-u-v)
  let b := fun s=>p.b.val (X s) (Y s) (Z s)
  let e := fun s=>p.e.val (X s) (Y s) (Z s)
  let F := fun s=>p.val (X s) (Y s) (Z s)
  let HH := fun s=>H (X s) (Y s) (Z s)
  have hb : HasDerivAt b (deriv b 0) 0 := (Base.along_differentiable p.b sx sy sz u v).hasDerivAt
  have he : HasDerivAt e (deriv e 0) 0 := (Base.along_differentiable p.e sx sy sz u v).hasDerivAt
  have hX : X 0=sx := signedSqrt_zero sx u
  have hY : Y 0=sy := signedSqrt_zero sy v
  have hZ : Z 0=sz := signedSqrt_zero sz (-u-v)
  have h0 : F 0=0 := by
    have hH : H sx sy sz=0 := by
      rcases hh with rfl|rfl|rfl <;> simp [H]
    have hxi : q sx=0 := sub_eq_zero.mpr hx
    have hyi : q sy=0 := sub_eq_zero.mpr hy
    simp [F,Coeff.val,hX,hY,hZ,hc,Base.val,hxi,hyi,hH]
  have hmin : IsLocalMin F 0 := by
    filter_upwards [signedSqrt_sphere_near_zero sx sy sz u v hx hy hz] with s hs
    rw [h0]
    exact hN _ _ _ hs
  let G := fun s : ℝ => (u*s)*b s+(v*s)*e s+
    p.aa*(u*s)^2+p.ab*(u*s)*(v*s)+p.bb*(v*s)^2+p.d*HH s
  have hG : HasDerivAt G (u*b 0+v*e 0) 0 := by
    have hu := (hasDerivAt_id (0:ℝ)).const_mul u
    have hv := (hasDerivAt_id (0:ℝ)).const_mul v
    have hH := three_sqrt_H_deriv_zero sx sy sz u v hh hh2
    have hD := (((((hu.mul hb).add (hv.mul he)).add ((hu.pow 2).const_mul p.aa)).add
      ((hu.const_mul p.ab).mul hv)).add ((hv.pow 2).const_mul p.bb)).add (hH.const_mul p.d)
    simpa [G,X,Y,Z,b,e,HH,pow_two] using hD
  have hFB : F=ᶠ[𝓝 0] G := by
    have hp (k : ℝ) : ∀ᶠ s in 𝓝 (0:ℝ), 0≤1+k*s := by
      exact ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).eventually
        (by simpa using le_mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [hp u,hp v] with s hs1 hs2
    have hx' : q (X s)=u*s := by unfold q X; rw [signedSqrt_sq hx hs1]; ring
    have hy' : q (Y s)=v*s := by unfold q Y; rw [signedSqrt_sq hy hs2]; ring
    simp [F,G,Coeff.val,hc,Base.val,hx',hy',b,e,HH]
  have hFD : HasDerivAt F (u*b 0+v*e 0) 0 := hG.congr_of_eventuallyEq hFB
  have hEq := hmin.hasDerivAt_eq_zero hFD
  simpa [b,e,hX,hY,hZ] using hEq

theorem Coeff.supporting_face (p : Coeff) (hn : p.nonnegative) (hmean : p.meanSeven=0) :
    p.c=⟨0,0,0,0,0,0,0⟩ ∧ p.b=⟨0,0,0,0,0,0,0⟩ ∧ p.e=⟨0,0,0,0,0,0,0⟩ ∧ 0≤p.d := by
  have hc := p.base_zero (p.meanSeven_zero_forces_vanishing hn hmean)
  have hB (x y z : ℝ) (hx : x^2=1) (hy : y^2=1) (hz : z^2=1)
      (h : x=-1 ∨ y=-1 ∨ z=-1)
      (h2 : x=-1 ∧ y=-1 ∨ x=-1 ∧ z=-1 ∨ y=-1 ∧ z=-1 ∨ x+y+z=1) :
      p.b.val x y z=0 ∧ p.e.val x y z=0 := by
    constructor
    · simpa using p.jet_equation hn hc x y z hx hy hz h h2 1 0
    · simpa using p.jet_equation hn hc x y z hx hy hz h h2 0 1
  have hb1 := hB (-1) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb2 := hB 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb3 := hB 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb4 := hB (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb5 := hB (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb6 := hB 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb7 := hB (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hc,Base.eq_zero_of_vanishSeven _ ⟨hb1.1,hb2.1,hb3.1,hb4.1,hb5.1,hb6.1,hb7.1⟩,
    Base.eq_zero_of_vanishSeven _ ⟨hb1.2,hb2.2,hb3.2,hb4.2,hb5.2,hb6.2,hb7.2⟩,?_⟩
  have hd := hn 1 1 1 (by norm_num [SphereQuartic])
  norm_num [Coeff.val,hc,Base.val,q,H] at hd
  linarith

#print axioms Coeff.supporting_face
end CDBipartite
