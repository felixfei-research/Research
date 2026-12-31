import CircumradiusDirichletBGIDraft

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem viscosity_super_min (D : Set E) (μ : ℝ) (u v : E→ℝ)
    (hu : LargestHessianViscositySuper D μ u)
    (hv : LargestHessianViscositySuper D μ v) :
    LargestHessianViscositySuper D μ (fun x=>min (u x) (v x)) := by
  intro x hx φ hφ hT e he
  change _+μ*min (u x) (v x)≤0
  by_cases h : u x≤v x
  · rw [min_eq_left h]
    exact hu x hx φ hφ ⟨hT.1.trans (min_eq_left h),
      hT.2.mono fun y hy=>hy.trans (min_le_left _ _)⟩ e he
  · have h' : v x≤u x := le_of_not_ge h
    rw [min_eq_right h']
    exact hv x hx φ hφ ⟨hT.1.trans (min_eq_right h'),
      hT.2.mono fun y hy=>hy.trans (min_le_right _ _)⟩ e he

theorem viscosity_super_shrink_parameter (D : Set E) (μ ν : ℝ) (hle : ν≤μ)
    (u : E→ℝ) (hu : ∀ x∈D,0≤u x)
    (h : LargestHessianViscositySuper D μ u) :
    LargestHessianViscositySuper D ν u := by
  intro x hx φ hφ hT e he
  have h0 := h x hx φ hφ hT e he
  exact (add_le_add_left (mul_le_mul_of_nonneg_right hle (hu x hx)) _).trans h0

theorem viscosity_super_positive_rescale (D : Set E) (μ a : ℝ) (ha : 0<a)
    (u : E→ℝ) (h : LargestHessianViscositySuper D μ u) :
    LargestHessianViscositySuper D μ (fun x=>a*u x) := by
  intro x hx φ hφ hT e he
  let ψ := fun y=>a⁻¹*φ y
  have hψ : ContDiffAt ℝ 2 ψ x := hφ.const_smul a⁻¹
  have hT' : LowerTestAtH u ψ x := by
    refine ⟨?_,?_⟩
    · change a⁻¹*φ x=u x
      rw [hT.1,←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
    · filter_upwards [hT.2] with y hy
      have le := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr ha.le)
      change a⁻¹*φ y≤a⁻¹*(a*u y) at le
      rwa [←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at le
  have heq : ∀ y, φ y=a*ψ y := by
    intro y
    simp only [ψ,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  have h0 := h x hx ψ hψ hT' e he
  calc
    _ = a*(deriv (deriv (fun t : ℝ=>ψ (x+t • e))) 0+μ*u x) := by
      rw [show (fun t : ℝ=>φ (x+t • e))=(fun t=>a*ψ (x+t • e)) from funext fun t=>heq _,
        axis_second_const_mul ψ x e hψ a]
      ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le h0

theorem viscosity_super_locally_eq (D : Set E) (μ : ℝ) (u v : E→ℝ)
    (hEq : ∀ x∈D, u =ᶠ[𝓝 x] v)
    (h : LargestHessianViscositySuper D μ u) :
    LargestHessianViscositySuper D μ v := by
  intro x hx φ hφ hT e he
  have hE := hEq x hx
  have hEx := hE.self_of_nhds
  rw [←hEx]
  exact h x hx φ hφ ⟨hT.1.trans hEx.symm,
    (hT.2.and hE).mono fun y hy=>by rw [hy.2]; exact hy.1⟩ e he

theorem viscosity_super_constant_contact (D : Set E) (μ b : ℝ) (hμ : 0<μ)
    (hb : 0<b) (u : E→ℝ) (h : LargestHessianViscositySuper D μ u)
    (x : E) (hx : x∈D) (he : ∃ e : E, ‖e‖=1)
    (hLower : ∀ᶠ y in 𝓝 x,b≤u y) :
    b<u x := by
  have hbx := hLower.self_of_nhds
  by_contra! hle
  have hEq : u x=b := le_antisymm hle hbx
  obtain ⟨e,he⟩ := he
  have h0 := h x hx (fun _=>b) contDiffAt_const ⟨hEq.symm,hLower⟩ e he
  simp [hEq] at h0
  exact (not_le_of_gt (mul_pos hμ hb)) h0

#print axioms viscosity_super_min
#print axioms viscosity_super_shrink_parameter
#print axioms viscosity_super_positive_rescale
#print axioms viscosity_super_locally_eq
#print axioms viscosity_super_constant_contact
end
end Circumradius
