import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith

/-! Uniformly bounded scalar bilinear limits extend from generators
whose spans are dense. This is the approximation step for stationary
L² correlations; it does not assert a stochastic mixing premise. -/

open Filter Set
open scoped Topology

namespace CriticalRange

variable {K E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem tendsto_uniform_linear_of_dense (l : Filter K) (S : Set E) (hd : Dense S)
    (L : K → E →ₗ[ℝ] ℝ) (B : ℝ) (hB : 0≤B)
    (hBound : ∀ k x, ‖L k x‖ ≤ B*‖x‖)
    (hS : ∀ x ∈ S, Tendsto (fun k => L k x) l (𝓝 0)) (x : E) :
    Tendsto (fun k => L k x) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hB1 : 0 < B+1 := by linarith
  have hδ : 0 < ε/2/(B+1) := div_pos (by linarith) hB1
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.1 (hd x) (ε/2/(B+1)) hδ
  have hx : ‖x-y‖ < ε/2/(B+1) := by rwa [← dist_eq_norm]
  have hnear : B*‖x-y‖ < ε/2 := by
    have hnear₁ := (lt_div_iff₀ hB1).1 hx
    exact (mul_le_mul_of_nonneg_right (show B ≤ B+1 by linarith) (norm_nonneg _)).trans_lt
      (by simpa only [mul_comm] using hnear₁)
  have hey := Metric.tendsto_nhds.1 (hS y hy) (ε/2) (by linarith)
  filter_upwards [hey] with k hk
  rw [dist_zero_right] at hk ⊢
  calc
    ‖L k x‖ = ‖(L k x-L k y)+L k y‖ := by rw [sub_add_cancel]
    _ ≤ ‖L k x-L k y‖+‖L k y‖ := norm_add_le _ _
    _ = ‖L k (x-y)‖+‖L k y‖ := by rw [map_sub]
    _ ≤ B*‖x-y‖+‖L k y‖ := add_le_add_right (hBound k (x-y)) _
    _ < ε := by linarith

private def tendingZeroSubspace (l : Filter K) (L : K → E →ₗ[ℝ] ℝ) : Submodule ℝ E where
  carrier := {x | Tendsto (fun k => L k x) l (𝓝 0)}
  zero_mem' := by
    simp only [Set.mem_setOf_eq,map_zero]
    exact tendsto_const_nhds
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    simpa only [map_add,add_zero] using hx.add hy
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    simpa only [map_smul,smul_eq_mul,mul_zero] using
      (tendsto_const_nhds (x:=c)).mul hx

private theorem tendsto_uniform_linear_of_spanning (l : Filter K) (S : Set E)
    (hd : Dense ((Submodule.span ℝ S : Submodule ℝ E) : Set E))
    (L : K → E →ₗ[ℝ] ℝ) (B : ℝ) (hB : 0≤B)
    (hBound : ∀ k x, ‖L k x‖ ≤ B*‖x‖)
    (hS : ∀ x ∈ S, Tendsto (fun k => L k x) l (𝓝 0)) (x : E) :
    Tendsto (fun k => L k x) l (𝓝 0) := by
  have hsub : Submodule.span ℝ S ≤ tendingZeroSubspace l L :=
    Submodule.span_le.2 hS
  exact tendsto_uniform_linear_of_dense l _ hd L B hB hBound (fun _ hy => hsub hy) x

/-- The extension to two arbitrary vectors is justified by a uniform
norm bound and two successive dense-span arguments, not assumed. -/
theorem tendsto_uniform_bilinear_of_spanning
    (l : Filter K) (S : Set E) (T : Set F)
    (hdS : Dense ((Submodule.span ℝ S : Submodule ℝ E) : Set E))
    (hdT : Dense ((Submodule.span ℝ T : Submodule ℝ F) : Set F))
    (L : K → E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (B : ℝ) (hB : 0≤B)
    (hBound : ∀ k x y, ‖L k x y‖ ≤ B*‖x‖*‖y‖)
    (hgen : ∀ x ∈ S, ∀ y ∈ T, Tendsto (fun k => L k x y) l (𝓝 0))
    (x : E) (y : F) :
    Tendsto (fun k => L k x y) l (𝓝 0) := by
  have hfirst (u : E) (hu : u ∈ S) (v : F) :
      Tendsto (fun k => L k u v) l (𝓝 0) :=
    tendsto_uniform_linear_of_spanning l T hdT (fun k => L k u) (B*‖u‖)
      (mul_nonneg hB (norm_nonneg u)) (fun k v => hBound k u v) (hgen u hu) v
  have hBoundFlip (k : K) (u : E) : ‖(L k).flip y u‖ ≤ (B*‖y‖)*‖u‖ := by
    change ‖L k u y‖ ≤ B*‖y‖*‖u‖
    calc
      _ ≤ B*‖u‖*‖y‖ := hBound k u y
      _ = _ := by rw [mul_assoc,mul_comm ‖u‖ ‖y‖,←mul_assoc]
  exact tendsto_uniform_linear_of_spanning l S hdS (fun k => (L k).flip y) (B*‖y‖)
    (mul_nonneg hB (norm_nonneg y)) hBoundFlip (fun u hu => hfirst u hu y) x

end CriticalRange
