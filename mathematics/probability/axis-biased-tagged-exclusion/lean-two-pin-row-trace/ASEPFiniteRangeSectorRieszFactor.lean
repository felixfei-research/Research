import ASEPFiniteRangeTrueEnergyEquiv
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepEnergyRieszBound {M H:Type*} [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (G:M→ₗ[ℂ] H) (v:H)
    (hv:v∈(LinearMap.range G).topologicalClosure) (C:ℝ) (hC:0≤C)
    (hT:∀m,‖inner ℂ v (G m)‖≤C*‖G m‖):‖v‖≤C:=by
  have hclosed:IsClosed {x:H|‖inner ℂ v x‖≤C*‖x‖}:=
    isClosed_le ((continuous_const.inner continuous_id).norm) (continuous_const.mul continuous_norm)
  have hc:∀x∈(LinearMap.range G).topologicalClosure,‖inner ℂ v x‖≤C*‖x‖:=by
    intro x hx
    apply (closure_minimal _ hclosed) (show x∈closure ((LinearMap.range G:Set H)) from hx)
    rintro _ ⟨m,rfl⟩
    exact hT m
  have h:=hc v hv
  have he:inner ℂ v v=((‖v‖^2:ℝ):ℂ):=by simpa using (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) v)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at h
  by_contra! hh
  have hp:0<‖v‖:=hC.trans_lt hh
  nlinarith [mul_pos hp (sub_pos.mpr hh)]

theorem asepEnergyRieszUnique {M H:Type*} [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (G:M→ₗ[ℂ] H) (v w:H)
    (hv:v∈(LinearMap.range G).topologicalClosure) (hw:w∈(LinearMap.range G).topologicalClosure)
    (hT:∀m,inner ℂ v (G m)=inner ℂ w (G m)):v=w:=by
  have h:=asepEnergyRieszBound G (v-w) (Submodule.sub_mem _ hv hw) 0 le_rfl (fun m=>by simp [inner_sub_left,hT m])
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

theorem asepSectorBoundedRieszOperator {M H V:Type*} [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (G:M→ₗ[ℂ] H) (L I:M→ₗ[ℂ] V) (C:ℝ) (hC:0≤C)
    (hB:∀u v,‖inner ℂ (L u) (I v)‖≤C*‖G u‖*‖G v‖):
    let E:=(LinearMap.range G).topologicalClosure
    ∃B:E→L[ℂ] E,∀u v,
      inner ℂ (B ⟨G u,(LinearMap.range G).le_topologicalClosure ⟨u,rfl⟩⟩).1 (G v)=inner ℂ (L u) (I v):=by
  intro E
  have H(u:M):∃w∈E,∀v,inner ℂ w (G v)=inner ℂ (L u) (I v):=
    actualLinearMapEnergyDualRiesz G ((innerSL ℂ (L u)).toLinearMap.comp I) (C*‖G u‖)
      (mul_nonneg hC (norm_nonneg _)) (hB u)
  let w(u:M):E:=⟨(H u).choose,(H u).choose_spec.1⟩
  have hw(u v:M):inner ℂ (w u).1 (G v)=inner ℂ (L u) (I v):=(H u).choose_spec.2 v
  let T:M→ₗ[ℂ] E:={
    toFun:=w
    map_add':=by
      intro u v
      apply Subtype.ext
      exact asepEnergyRieszUnique G (w (u+v)).1 (w u+w v).1 (w (u+v)).2 (w u+w v).2 (fun z=>by
        change _=inner ℂ ((w u).1+(w v).1) (G z)
        rw [hw,inner_add_left,hw,hw,map_add,inner_add_left])
    map_smul':=by
      intro a u
      apply Subtype.ext
      exact asepEnergyRieszUnique G (w (a • u)).1 (a • w u).1 (w (a • u)).2 (a • w u).2 (fun z=>by
        change _=inner ℂ (a • (w u).1) (G z)
        rw [hw,inner_smul_left,hw,map_smul,inner_smul_left])}
  have hT:∀u,‖T u‖≤C*‖G u‖:=by
    intro u
    exact asepEnergyRieszBound G (w u).1 (w u).2 (C*‖G u‖) (mul_nonneg hC (norm_nonneg _))
      (fun v=>by rw [hw];exact hB u v)
  haveI:CompleteSpace E:=(Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨B,hB'⟩:=actualLinearMapRangeBoundedFactor G T C hC hT
  exact ⟨B,fun u v=>by rw [hB'];exact hw u v⟩

#print axioms asepEnergyRieszBound
#print axioms asepEnergyRieszUnique
#print axioms asepSectorBoundedRieszOperator
end
end ASEPTwoPin
