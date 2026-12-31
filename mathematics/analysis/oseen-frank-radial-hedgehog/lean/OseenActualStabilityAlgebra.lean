import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
noncomputable section
namespace OseenStability
abbrev V := Fin 3 → ℝ
abbrev M := Fin 3 → Fin 3 → ℝ
def dot (u v : V) : ℝ := u 0*v 0+u 1*v 1+u 2*v 2
def tr (A : M) : ℝ := A 0 0+A 1 1+A 2 2
def fsq (A : M) : ℝ := dot (A 0) (A 0)+dot (A 1) (A 1)+dot (A 2) (A 2)
def ct (A B : M) : ℝ := dot (A 0) (B 0)+dot (A 1) (B 1)+dot (A 2) (B 2)
def trans (A : M) : M := fun i j => A j i
def proj (e : V) : M := fun i j => (if i=j then 1 else 0)-e i*e j
def matVec (A : M) (v : V) : V := fun i=>dot (A i) v
def cross (u v : V) : V := ![u 1*v 2-u 2*v 1,u 2*v 0-u 0*v 2,u 0*v 1-u 1*v 0]
def curl (A : M) : V := ![A 2 1-A 1 2,A 0 2-A 2 0,A 1 0-A 0 1]
def symTraceFree (e : V) (A : M) : M := fun i j => A i j+A j i-tr A*proj e i j

theorem fsq_nonneg (A : M) : 0 ≤ fsq A := by
  unfold fsq dot
  nlinarith only [sq_nonneg (A 0 0),sq_nonneg (A 0 1),sq_nonneg (A 0 2),sq_nonneg (A 1 0),sq_nonneg (A 1 1),sq_nonneg (A 1 2),sq_nonneg (A 2 0),sq_nonneg (A 2 1),sq_nonneg (A 2 2)]

theorem ct_proj (e : V) (A : M) (h : matVec A e = 0) : ct A (proj e)=tr A := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [matVec,dot] at h0 h1 h2
  unfold ct dot tr proj
  norm_num [show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  linear_combination -e 0*h0-e 1*h1-e 2*h2

theorem ct_proj_trans (e : V) (A : M) (h : matVec A e = 0) :
    ct (trans A) (proj e)=tr A := by
  have he := ct_proj e A h
  unfold ct dot proj trans tr at *
  norm_num [show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] at *
  linear_combination he

theorem proj_fsq (e : V) (he : dot e e=1) : fsq (proj e)=2 := by
  unfold fsq dot proj at *
  norm_num [show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  linear_combination (e 0^2+e 1^2+e 2^2-1)*he

theorem sym_trace_free_expansion (e : V) (A : M) (he : dot e e=1)
    (h : matVec A e=0) :
    fsq (symTraceFree e A)=2*(fsq A+ct A (trans A)-(tr A)^2) := by
  have hc:=ct_proj e A h
  have hd:=ct_proj_trans e A h
  have hp:=proj_fsq e he
  unfold fsq symTraceFree ct trans tr dot proj at *
  norm_num [show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] at *
  linear_combination -2*(A 0 0+A 1 1+A 2 2)*hc-2*(A 0 0+A 1 1+A 2 2)*hd+
    (A 0 0+A 1 1+A 2 2)^2*hp

theorem tangent_rank_two_trace (e : V) (A:M) (he : dot e e=1) (h : matVec A e=0) :
    (tr A)^2-ct A (trans A) ≤ fsq A := by
  have hnon:=fsq_nonneg (symTraceFree e A)
  rw [sym_trace_free_expansion e A he h] at hnon
  linarith

theorem curl_fsq (A : M) : dot (curl A) (curl A)=fsq A-ct A (trans A) := by
  simp [curl,dot,fsq,ct,trans]
  ring

#print axioms tangent_rank_two_trace
#print axioms curl_fsq
end OseenStability
