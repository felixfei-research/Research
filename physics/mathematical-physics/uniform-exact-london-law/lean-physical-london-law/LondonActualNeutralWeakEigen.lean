import LondonActualNeutralLocalGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 20000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonNeutralBilinear (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x:E,0≤W x ∧ W x≤δ)
    (u v:LondonAtomicH1Graph μ):ℝ:=
    (1/2:ℝ)*⟪londonAtomicCovCLM μ u,londonAtomicCovCLM μ v⟫_ℝ-
    ⟪londonNeutralShellWeightCLM μ W hW hδ hB u.1,londonNeutralShellWeightCLM μ W hW hδ hB v.1⟫_ℝ

lemma london_neutral_bilinear_diag (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x:E,0≤W x ∧ W x≤δ)
    (u:LondonAtomicH1Graph μ):
    londonNeutralBilinear μ W hW hδ hB u u=londonNeutralShellEnergy μ W u:=by
  unfold londonNeutralBilinear londonNeutralShellEnergy londonAtomicGraphEnergy
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,london_neutral_shell_weight_norm μ W hW hδ hB]
  ring

lemma london_neutral_bilinear_symm (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x:E,0≤W x ∧ W x≤δ)
    (u v:LondonAtomicH1Graph μ):
    londonNeutralBilinear μ W hW hδ hB u v=londonNeutralBilinear μ W hW hδ hB v u:=by
  unfold londonNeutralBilinear
  rw [real_inner_comm (londonAtomicCovCLM μ v),real_inner_comm (londonNeutralShellWeightCLM μ W hW hδ hB v.1)]

lemma london_neutral_bilinear_add (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x:E,0≤W x ∧ W x≤δ)
    (a u v:LondonAtomicH1Graph μ):
    londonNeutralBilinear μ W hW hδ hB (a+u) v=londonNeutralBilinear μ W hW hδ hB a v+londonNeutralBilinear μ W hW hδ hB u v:=by
  unfold londonNeutralBilinear
  simp only [map_add,Prod.fst_add,inner_add_left]
  ring

lemma london_neutral_bilinear_smul (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x:E,0≤W x ∧ W x≤δ)
    (t:ℝ)(u v:LondonAtomicH1Graph μ):
    londonNeutralBilinear μ W hW hδ hB (t•u) v=t*londonNeutralBilinear μ W hW hδ hB u v:=by
  unfold londonNeutralBilinear
  rw [show (t•u).1=t•u.1 by rfl]
  simp only [map_smul,real_inner_smul_left]
  ring

/-- For any actual attained Dirichlet minimum the corresponding
physical weak eigenvalue equation holds against every member of the
closed graph domain. No regularity or abstract spectrum premise. -/
theorem actual_london_neutral_dirichlet_weak_eigen (hDim:Module.finrank ℝ E=3)
    (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x:E,0≤W x ∧ W x≤δ)
    (ℓ:ℝ)(u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicDirichlet μ ℓ)(hMu:‖u.1‖=1)
    (hE:londonNeutralShellEnergy μ W u=londonNeutralDirichletInf μ W ℓ):
    ∀v:LondonAtomicH1Graph μ,v∈londonAtomicDirichlet μ ℓ→
      londonNeutralBilinear μ W hW hδ hB u v=londonNeutralDirichletInf μ W ℓ*⟪u.1,v.1⟫_ℝ:=by
  let V:=londonAtomicDirichlet μ ℓ
  let Q:=londonNeutralShellEnergy μ W
  let A:=londonNeutralBilinear μ W hW hδ hB
  let e:=londonNeutralDirichletInf μ W ℓ
  let S:=londonVariationalValues V (ContinuousLinearMap.fst ℝ (Lp ℝ 2 μ) (Lp E 2 μ)) Q
  have hBb:BddBelow S:=by
    refine ⟨-δ,?_⟩
    intro q hq
    obtain ⟨z,hz,hMz,hQz⟩:=hq
    change ‖z.1‖=1 at hMz
    rw [←hQz]
    have H:0≤londonAtomicGraphEnergy μ z:=by unfold londonAtomicGraphEnergy;positivity
    have G:=(london_neutral_shell_expectation_bounds μ W hW hδ hB z.1).2
    rw [hMz,one_pow,mul_one] at G
    unfold Q londonNeutralShellEnergy
    linarith only [H,G]
  have hNonneg(z:LondonAtomicH1Graph μ)(hz:z∈V):0≤Q z-e*‖z.1‖^2:=by
    by_cases hZ:z.1=0
    · have hC:=london_atomic_dirichlet_in_atomic μ ℓ z hz
      have h0:=london_atomic_dirichlet_in_atomic μ ℓ 0 V.zero_mem
      have hEq:z=0:=actual_london_atomic_graph_unique_gradient μ hDim z 0 hC h0 hZ
      rw [hEq]
      have H:Q 0=0:=by
        have H:=london_neutral_energy_smul μ W hW hδ hB 0 z
        simpa [Q] using H
      simp [H]
    · let m:=‖z.1‖
      have hm:0<m:=norm_pos_iff.mpr hZ
      let z1:=m⁻¹•z
      have hM1:‖z1.1‖=1:=by change ‖m⁻¹•z.1‖=1;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm)];exact inv_mul_cancel₀ hm.ne'
      have hL:e≤Q z1:=csInf_le hBb ⟨z1,V.smul_mem _ hz,hM1,rfl⟩
      have hQ1:Q z1=m⁻¹^2*Q z:=london_neutral_energy_smul μ W hW hδ hB _ _
      rw [hQ1] at hL
      have HH:=mul_le_mul_of_nonneg_right hL (sq_nonneg m)
      rw [show m⁻¹^2*Q z*m^2=Q z by field_simp [hm.ne']] at HH
      exact sub_nonneg.mpr HH
  intro v hv
  let α:=A u v-e*⟪u.1,v.1⟫_ℝ
  let β:=Q v-e*‖v.1‖^2
  have hPoly(t:ℝ):0≤2*t*α+t^2*β:=by
    have H:=hNonneg (u+t•v) (V.add_mem hu (V.smul_mem _ hv))
    have hDiag(z:LondonAtomicH1Graph μ):Q z=A z z:=(london_neutral_bilinear_diag μ W hW hδ hB z).symm
    have hAdd(a b c:LondonAtomicH1Graph μ):A (a+b) c=A a c+A b c:=london_neutral_bilinear_add μ W hW hδ hB a b c
    have hSmul(t:ℝ)(a c:LondonAtomicH1Graph μ):A (t•a) c=t*A a c:=london_neutral_bilinear_smul μ W hW hδ hB t a c
    have hSymm(a c:LondonAtomicH1Graph μ):A a c=A c a:=london_neutral_bilinear_symm μ W hW hδ hB a c
    have hQ:Q (u+t•v)=Q u+2*t*A u v+t^2*Q v:=by
      rw [hDiag (u+t•v),hAdd,hSmul,hSymm u (u+t•v),hAdd,hSmul,hSymm v (u+t•v),hAdd,hSmul,hSymm v u,←hDiag u,←hDiag v]
      ring
    have hNorm:‖(u+t•v).1‖^2=1+2*t*⟪u.1,v.1⟫_ℝ+t^2*‖v.1‖^2:=by
      change ‖u.1+t•v.1‖^2=_
      rw [norm_add_sq_real,hMu,norm_smul,real_inner_smul_right,Real.norm_eq_abs,mul_pow,sq_abs]
      ring
    rw [hQ,hNorm,show Q u=e from hE] at H
    unfold α β
    nlinarith only [H]
  have hβ:0≤β:=hNonneg v hv
  have hβ1:0<β+1:=by linarith
  have hA0:α=0:=by
    by_contra hn
    have HH:=hPoly (-α/(β+1))
    have Hfactor:=mul_le_mul_of_nonneg_left HH (sq_nonneg (β+1))
    have Hexpr:(β+1)^2*(2*(-α/(β+1))*α+(-α/(β+1))^2*β)=-α^2*(β+2):=by
      field_simp [hβ1.ne']
      ring
    rw [mul_zero,Hexpr] at Hfactor
    have Hneg: -α^2*(β+2)<0:=mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hn)) (by linarith)
    exact not_lt_of_ge Hfactor Hneg
  exact sub_eq_zero.mp hA0

#print axioms actual_london_neutral_dirichlet_weak_eigen
end
end LondonLower
