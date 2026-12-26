import ScottFiniteCoulombHamiltonian

namespace ScottFourier
noncomputable section
open Filter Set
open scoped ComplexConjugate InnerProductSpace Topology LinearPMap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def spectatorScaledOffset (B:H→ₗ.[ℂ] H)(s E:ℝ):H→ₗ.[ℂ] H where
  domain:=B.domain
  toFun:=(s:ℂ) • (B.toFun-(E:ℂ) • B.domain.subtype)

theorem spectator_scaled_offset_selfadjoint (B:H→ₗ.[ℂ] H)(hB:IsSelfAdjoint B)
    {s E:ℝ}(hs:0<s):IsSelfAdjoint (spectatorScaledOffset B s E):=by
  let A:=spectatorScaledOffset B s E
  have hD:Dense (A.domain:Set H):=hB.dense_domain
  have hBs:B.IsFormalAdjoint B:=by
    have hh:=LinearPMap.adjoint_isFormalAdjoint hD
    -- hD has exactly the domain of B.
    have h:=LinearPMap.adjoint_isFormalAdjoint (T:=B) hB.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hB] at h
    exact h
  have hSym:A.IsFormalAdjoint A:=by
    intro u v
    change ⟪(s:ℂ) • (B u-(E:ℂ) • (u:H)),(v:H)⟫_ℂ=
      ⟪(u:H),(s:ℂ) • (B v-(E:ℂ) • (v:H))⟫_ℂ
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,inner_sub_left,inner_sub_right,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,hBs u v]
  change A.adjoint=A
  apply le_antisymm _ (LinearPMap.IsFormalAdjoint.le_adjoint hD hSym)
  apply LinearPMap.le_of_le_graph
  rintro ⟨x,w⟩ hx
  obtain ⟨y,hy⟩:=A.adjoint.mem_graph_iff.mp hx
  change (y:H)=x ∧ A.adjoint y=w at hy
  have hPair (v:B.domain):⟪(s:ℂ)⁻¹ • w+(E:ℂ) • x,(v:H)⟫_ℂ=⟪x,B v⟫_ℂ:=by
    have hp:=LinearPMap.adjoint_isFormalAdjoint hD y (show A.domain from v)
    rw [hy.1,hy.2] at hp
    change ⟪w,(v:H)⟫_ℂ=⟪x,(s:ℂ) • (B v-(E:ℂ) • (v:H))⟫_ℂ at hp
    rw [inner_smul_right,inner_sub_right,inner_smul_right] at hp
    rw [inner_add_left,inner_smul_left,inner_smul_left,map_inv₀,Complex.conj_ofReal,Complex.conj_ofReal]
    field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
    linear_combination hp
  let yB:B.adjoint.domain:=⟨x,LinearPMap.mem_adjoint_domain_of_exists x ⟨_,hPair⟩⟩
  have hky:B.adjoint yB=(s:ℂ)⁻¹ • w+(E:ℂ) • x:=
    LinearPMap.adjoint_apply_eq hB.dense_domain yB hPair
  have hBg:(x,(s:ℂ)⁻¹ • w+(E:ℂ) • x)∈B.adjoint.graph:=by
    rw [←hky]
    exact B.adjoint.mem_graph yB
  rw [LinearPMap.isSelfAdjoint_def.mp hB] at hBg
  obtain ⟨u,hu⟩:=B.mem_graph_iff.mp hBg
  change (u:H)=x ∧ B u=(s:ℂ)⁻¹ • w+(E:ℂ) • x at hu
  refine A.mem_graph_iff.mpr ⟨u,hu.1,?_⟩
  change (s:ℂ) • (B u-(E:ℂ) • (u:H))=w
  rw [hu.1,hu.2,add_sub_cancel_right,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'),one_smul]

theorem spectator_scaled_offset_nonnegative (B:H→ₗ.[ℂ] H)
    {s E:ℝ}(hs:0<s)(hE:∀ u:B.domain,E*‖(u:H)‖^2≤(⟪(u:H),B u⟫_ℂ).re):
    ∀ u:(spectatorScaledOffset B s E).domain,
      0≤(⟪(u:H),spectatorScaledOffset B s E u⟫_ℂ).re:=by
  intro u
  change 0≤(⟪(u:H),(s:ℂ) • (B u-(E:ℂ) • (u:H))⟫_ℂ).re
  rw [inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    inner_sub_right,Complex.sub_re,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hsQ:(⟪(u:H),(u:H)⟫_ℂ).re=‖(u:H)‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) (u:H)).symm
  rw [hsQ]
  exact mul_nonneg hs.le (sub_nonneg.mpr (hE u))

open ScottActual MeasureTheory
open scoped ENNReal BigOperators
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SFinite μ]
variable {ι:Type*} [Fintype ι]
local notation "L" => Lp V 2 (μ.prod (volume:Measure Space))

/-- The scaled physical spectator offset is positive self-adjoint for
the actual finite Coulomb perturbation of the supplied kinetic. The
ionic lower bound relative to the full-system energy is explicit. -/
theorem actual_coulomb_spectator_offset
    (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    (J:ι→H≃ₗᵢ[ℂ] L)(c:ι→Ω→Space)(hc:∀ j,Measurable (c j))
    (h:∀ j u,CoulombCoordinateGraph μ A (J j) u)(z:ι→ℝ)
    {s E:ℝ}(hs:0<s)
    (hE:∀ u:A.domain,E*‖(u:H)‖^2≤(⟪(u:H),A u+finiteCoulombPotential μ A J c hc h z u⟫_ℂ).re):
    let B:=spectatorPerturbation A (finiteCoulombPotential μ A J c hc h z)
    let C:=spectatorScaledOffset B s E
    IsSelfAdjoint C ∧ (∀ u:C.domain,0≤(⟪(u:H),C u⟫_ℂ).re):=by
  exact ⟨spectator_scaled_offset_selfadjoint _ (actual_finite_coulomb_hamiltonian_selfadjoint μ A hA hpos J c hc h z) hs,
    spectator_scaled_offset_nonnegative _ hs hE⟩

end
end ScottFourier
#print axioms ScottFourier.spectator_scaled_offset_selfadjoint
#print axioms ScottFourier.actual_coulomb_spectator_offset
