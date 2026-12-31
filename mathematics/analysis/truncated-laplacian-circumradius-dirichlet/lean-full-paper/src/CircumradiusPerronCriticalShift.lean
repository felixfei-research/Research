import CircumradiusPerronNormalize

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

theorem physical_mode_unit_direction : ∃ e : E,‖e‖=1 := by
  obtain ⟨e,he⟩ := (NormedSpace.sphere_nonempty (x:=(0:E)) (r:=1)).mpr (by norm_num)
  exact ⟨e,by simpa [mem_sphere,dist_eq_norm] using he⟩

theorem positive_mode_ge_boundary (D : Set E) (hO : IsOpen D) (hK : IsCompact (closure D))
    (hN : D.Nonempty) (μ β : ℝ) (hμ : 0<μ) (u : E→ℝ)
    (huC : ContinuousOn u (closure D)) (huP : ∀ x∈D,0<u x)
    (hTrace : ∀ y∈closure D,y∉D → u y=β)
    (hS : LargestHessianViscositySuper D μ u) :
    ∀ y∈closure D,β≤u y := by
  obtain ⟨x,hx,hMin⟩ := hK.exists_isMinOn (hN.mono subset_closure) huC
  have hxN : x∉D := by
    intro hxD
    have hlower : ∀ᶠ y in 𝓝 x,u x≤u y :=
      (show ∀ᶠ y in 𝓝 x,y∈D from hO.mem_nhds hxD).mono fun y hy=>hMin (subset_closure hy)
    exact (lt_irrefl _)
      (viscosity_super_constant_contact D μ (u x) hμ (huP x hxD) u hS x hxD
        physical_mode_unit_direction hlower)
  intro y hy
  rw [←hTrace x hx hxN]
  exact hMin hy

theorem critical_positive_trace_impossible (D : Set E) (hO : IsOpen D) (hC : Convex ℝ D)
    (hK : IsCompact (closure D)) (hN : D.Nonempty) (c : E)
    (hMin : ∀ d,enclosingRadiusAt (closure D) c≤enclosingRadiusAt (closure D) d)
    (μ β : ℝ) (hμ : 0<μ)
    (hμEq : μ=(Real.pi/(2*enclosingRadiusAt (closure D) c))^2)
    (u : E→ℝ) (huC : ContinuousOn u D) (huB : ∀ x∈D, β≤u x ∧ u x≤1)
    (hS : LargestHessianViscositySuper D μ u) : β≤0 := by
  by_contra! hb
  let ν := μ+μ*β
  let w := fun x=>u x-β
  have hwP (x : E) (hx : x∈D) : 0<w x := by
    have hLower : ∀ᶠ y in 𝓝 x,β≤u y :=
      (show ∀ᶠ y in 𝓝 x,y∈D from hO.mem_nhds hx).mono fun y hy=>(huB y hy).1
    exact sub_pos.mpr (viscosity_super_constant_contact D μ β hμ hb u hS x hx
      physical_mode_unit_direction hLower)
  have hwS : LargestHessianViscositySuper D ν w := by
    intro x hx φ hφ hT e he
    let ψ := fun y=>φ y+β
    have hψ : ContDiffAt ℝ 2 ψ x := hφ.add contDiffAt_const
    have hT' : LowerTestAtH u ψ x := by
      refine ⟨?_,?_⟩
      · dsimp [ψ]
        have hh := hT.1
        change φ x=u x-β at hh
        linarith only [hh]
      · filter_upwards [hT.2] with y hy
        change φ y+β≤u y
        change φ y≤u y-β at hy
        linarith
    have h0 := hS x hx ψ hψ hT' e he
    have hd : deriv (fun t : ℝ=>ψ (x+t • e))=deriv (fun t : ℝ=>φ (x+t • e)) := by
      funext t
      exact deriv_add_const β
    rw [hd] at h0
    change _+ν*(u x-β)≤0
    have hM : ν*(u x-β)≤μ*u x := by
      dsimp [ν]
      have hh := mul_nonneg (mul_nonneg hμ.le hb.le) (sub_nonneg.mpr (huB x hx).2)
      nlinarith only [hh,mul_nonneg hμ.le hb.le,mul_nonneg hμ.le (sq_nonneg β)]
    linarith only [h0,hM]
  have hwC : ContinuousOn w D := huC.sub continuousOn_const
  have hh := circumradius_upper_bound_for_actual_viscosity_supersolution D hO hC hK hN c hMin ν w
    hwC.lowerSemicontinuousOn hwP hwS
  rw [←hμEq] at hh
  dsimp [ν] at hh
  nlinarith only [hh,mul_pos hμ hb]

#print axioms positive_mode_ge_boundary
#print axioms critical_positive_trace_impossible
end
end Circumradius
