import CDBipSphere
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter
open scoped Topology
noncomputable section
namespace CDBipartite

structure Base where
  c : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  xy : ℝ
  xz : ℝ
  yz : ℝ

def Base.val (p : Base) (x y z : ℝ) : ℝ :=
  p.c+p.x*x+p.y*y+p.z*z+p.xy*x*y+p.xz*x*z+p.yz*y*z

structure Coeff where
  c : Base
  b : Base
  e : Base
  aa : ℝ
  ab : ℝ
  bb : ℝ
  d : ℝ

def Coeff.val (p : Coeff) (x y z : ℝ) : ℝ :=
  p.c.val x y z+q x*p.b.val x y z+q y*p.e.val x y z+
    p.aa*(q x)^2+p.ab*q x*q y+p.bb*(q y)^2+p.d*H x y z

def Base.vanishSeven (p : Base) : Prop :=
  p.val (-1) 1 1=0 ∧ p.val 1 (-1) 1=0 ∧ p.val 1 1 (-1)=0 ∧
  p.val (-1) (-1) 1=0 ∧ p.val (-1) 1 (-1)=0 ∧ p.val 1 (-1) (-1)=0 ∧
  p.val (-1) (-1) (-1)=0

def Coeff.vanishSeven (p : Coeff) : Prop :=
  p.val (-1) 1 1=0 ∧ p.val 1 (-1) 1=0 ∧ p.val 1 1 (-1)=0 ∧
  p.val (-1) (-1) 1=0 ∧ p.val (-1) 1 (-1)=0 ∧ p.val 1 (-1) (-1)=0 ∧
  p.val (-1) (-1) (-1)=0

def Coeff.meanSeven (p : Coeff) : ℝ :=
  (p.val (-1) 1 1+p.val 1 (-1) 1+p.val 1 1 (-1)+p.val (-1) (-1) 1+
    p.val (-1) 1 (-1)+p.val 1 (-1) (-1)+p.val (-1) (-1) (-1))/7

def Coeff.nonnegative (p : Coeff) : Prop := ∀ x y z, SphereQuartic x y z → 0≤p.val x y z

theorem Base.eq_zero_of_vanishSeven (p : Base) (h : p.vanishSeven) :
    p=⟨0,0,0,0,0,0,0⟩ := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  cases p with
  | mk c x y z xy xz yz =>
    norm_num [Base.val] at h1 h2 h3 h4 h5 h6 h7
    congr <;> linarith

theorem Coeff.meanSeven_zero_forces_vanishing (p : Coeff) (h : p.nonnegative) (hΛ : p.meanSeven=0) :
    p.vanishSeven := by
  have h1 := h (-1) 1 1 (by norm_num [SphereQuartic])
  have h2 := h 1 (-1) 1 (by norm_num [SphereQuartic])
  have h3 := h 1 1 (-1) (by norm_num [SphereQuartic])
  have h4 := h (-1) (-1) 1 (by norm_num [SphereQuartic])
  have h5 := h (-1) 1 (-1) (by norm_num [SphereQuartic])
  have h6 := h 1 (-1) (-1) (by norm_num [SphereQuartic])
  have h7 := h (-1) (-1) (-1) (by norm_num [SphereQuartic])
  unfold Coeff.meanSeven at hΛ
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem Coeff.base_zero (p : Coeff) (h : p.vanishSeven) : p.c=⟨0,0,0,0,0,0,0⟩ := by
  apply Base.eq_zero_of_vanishSeven
  simpa [Coeff.vanishSeven,Base.vanishSeven,Coeff.val,q,H] using h

def signedSqrt (s c t : ℝ) : ℝ := s * Real.sqrt (1+c*t)

theorem signedSqrt_zero (s c : ℝ) : signedSqrt s c 0=s := by simp [signedSqrt]

theorem signedSqrt_deriv (s c : ℝ) : HasDerivAt (signedSqrt s c) (s*c/2) 0 := by
  have h := (((hasDerivAt_id (0:ℝ)).const_mul c).const_add 1).sqrt
    (by norm_num : 1+c*(0:ℝ)≠0)
  convert h.const_mul s using 1 <;> simp [signedSqrt] <;> ring

theorem signedSqrt_sq {s c t : ℝ} (hs : s^2=1) (ht : 0≤1+c*t) :
    signedSqrt s c t ^ 2=1+c*t := by simp [signedSqrt,mul_pow,Real.sq_sqrt ht,hs]

theorem signedSqrt_sphere_near_zero (sx sy sz u v : ℝ)
    (hx : sx^2=1) (hy : sy^2=1) (hz : sz^2=1) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      SphereQuartic (signedSqrt sx u s) (signedSqrt sy v s) (signedSqrt sz (-u-v) s) := by
  have he (c : ℝ) : ∀ᶠ s in 𝓝 (0:ℝ), 0≤1+c*s := by
    exact ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).eventually
      (by simpa using le_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [he u,he v,he (-u-v)] with s hs1 hs2 hs3
  unfold SphereQuartic
  rw [signedSqrt_sq hx hs1,signedSqrt_sq hy hs2,signedSqrt_sq hz hs3]
  ring

theorem Base.val_continuous_along (p : Base) (sx sy sz u v : ℝ) :
    Continuous (fun s=>p.val (signedSqrt sx u s) (signedSqrt sy v s) (signedSqrt sz (-u-v) s)) := by
  unfold Base.val signedSqrt
  fun_prop

theorem three_sqrt_H_deriv_zero (sx sy sz u v : ℝ)
    (h : sx=-1 ∨ sy=-1 ∨ sz=-1)
    (h2 : sx=-1 ∧ sy=-1 ∨ sx=-1 ∧ sz=-1 ∨ sy=-1 ∧ sz=-1 ∨ sx+sy+sz=1) :
    HasDerivAt (fun s=>H (signedSqrt sx u s) (signedSqrt sy v s) (signedSqrt sz (-u-v) s)) 0 0 := by
  have hp := (signedSqrt_deriv sx u).const_add 1
  have hq := (signedSqrt_deriv sy v).const_add 1
  have hr := (signedSqrt_deriv sz (-u-v)).const_add 1
  have hs := (((signedSqrt_deriv sx u).add (signedSqrt_deriv sy v)).add
    (signedSqrt_deriv sz (-u-v))).sub_const 1
  have he := (((hp.mul hq).mul hr).mul hs)
  have hVal : ∀ c : ℝ, signedSqrt sx c 0=sx ∧ signedSqrt sy c 0=sy ∧ signedSqrt sz c 0=sz := by
    intro c; simp [signedSqrt_zero]
  dsimp only [Pi.mul_apply] at he
  simp only [signedSqrt_zero] at he
  rcases h2 with h2|h2|h2|h2
  · rcases h2 with ⟨rfl,rfl⟩
    simpa [H] using he
  · rcases h2 with ⟨rfl,rfl⟩
    simpa [H] using he
  · rcases h2 with ⟨rfl,rfl⟩
    simpa [H] using he
  · have h2' : sx+sy+sz-1=0 := sub_eq_zero.mpr h2
    rcases h with rfl | rfl | rfl <;> simpa [H,signedSqrt_zero,h2'] using he

#print axioms Base.eq_zero_of_vanishSeven
#print axioms three_sqrt_H_deriv_zero
end CDBipartite
