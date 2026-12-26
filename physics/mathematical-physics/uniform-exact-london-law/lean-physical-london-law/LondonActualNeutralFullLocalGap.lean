import LondonActualManyLiteralNeutralForm
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 25000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*}[Fintype I][DecidableEq I]

/-- The actual local neutral orthogonal spectral gap controls the
excited mass of every vector, not only vectors pre-assumed orthogonal
to the ground. The minimizing ground component costs exactly zero
after the true local energy shift. -/
theorem actual_london_neutral_full_local_gap (hDim:Module.finrank ℝ E=3)
    (W:E→ℝ)(hW:Measurable W){d:ℝ}(hd:0≤d)(hB:∀x:E,0≤W x ∧ W x≤d)
    (ℓ:ℝ)(u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicDirichlet μ ℓ)(hMu:‖u.1‖=1)
    (hE:londonNeutralShellEnergy μ W u=londonNeutralDirichletInf μ W ℓ)
    (γ:ℝ)(hGap:∀v:LondonAtomicH1Graph μ,v∈londonAtomicDirichlet μ ℓ→⟪v.1,u.1⟫_ℝ=0→
      γ*‖v.1‖^2≤londonNeutralShellEnergy μ W v-londonNeutralDirichletInf μ W ℓ*‖v.1‖^2)
    (v:LondonAtomicH1Graph μ)(hv:v∈londonAtomicDirichlet μ ℓ):
    γ*(‖v.1‖^2-⟪u.1,v.1⟫_ℝ^2)≤londonNeutralShellEnergy μ W v-londonNeutralDirichletInf μ W ℓ*‖v.1‖^2:=by
  let e:=londonNeutralDirichletInf μ W ℓ
  let c:=⟪u.1,v.1⟫_ℝ
  let z:=v+(-c)•u
  have hz:z∈londonAtomicDirichlet μ ℓ:=(londonAtomicDirichlet μ ℓ).add_mem hv ((londonAtomicDirichlet μ ℓ).smul_mem _ hu)
  have hO:⟪z.1,u.1⟫_ℝ=0:=by
    change ⟪v.1+(-c)•u.1,u.1⟫_ℝ=0
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hMu,one_pow,mul_one,real_inner_comm u.1 v.1]
    unfold c;ring
  have hNorm:‖z.1‖^2=‖v.1‖^2-c^2:=by
    change ‖v.1+(-c)•u.1‖^2=_
    rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hMu,one_pow,mul_one,real_inner_smul_right,real_inner_comm u.1 v.1]
    unfold c;ring
  let A:=londonNeutralBilinear μ W hW hd hB
  let Q:=londonNeutralShellEnergy μ W
  have hD(w:LondonAtomicH1Graph μ):Q w=A w w:=(london_neutral_bilinear_diag μ W hW hd hB w).symm
  have hAdd(a b c:LondonAtomicH1Graph μ):A (a+b) c=A a c+A b c:=london_neutral_bilinear_add μ W hW hd hB a b c
  have hSmul(a:ℝ)(p q:LondonAtomicH1Graph μ):A (a•p) q=a*A p q:=london_neutral_bilinear_smul μ W hW hd hB a p q
  have hSym(a b:LondonAtomicH1Graph μ):A a b=A b a:=london_neutral_bilinear_symm μ W hW hd hB a b
  have hWeak:A u v=e*c:=actual_london_neutral_dirichlet_weak_eigen μ hDim W hW hd hB ℓ u hu hMu hE v hv
  have hEnergy:Q z=Q v-e*c^2:=by
    unfold z
    rw [hD (v+(-c)•u),hAdd,hSmul,hSym v (v+(-c)•u),hAdd,hSmul,hSym u (v+(-c)•u),hAdd,hSmul,hSym v u,←hD v,←hD u,hWeak,show Q u=e from hE]
    ring
  have H:=hGap z hz hO
  change γ*‖z.1‖^2≤Q z-e*‖z.1‖^2 at H
  rw [hNorm,hEnergy] at H
  change γ*(‖v.1‖^2-c^2)≤Q v-e*‖v.1‖^2
  nlinarith only [H]

/-- The same spectral gap on the literal one-coordinate C¹ core, with
the exact scalar overlap entering the actual defect fiber ledger. -/
theorem actual_london_neutral_literal_local_gap (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (W:E→ℝ)(hW:Measurable W){d:ℝ}(hd:0≤d)(hB:∀x:E,0≤W x ∧ W x≤d)
    (ℓ:ℝ)(u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicDirichlet μ ℓ)(hMu:‖u.1‖=1)
    (hE:londonNeutralShellEnergy μ W u=londonNeutralDirichletInf μ W ℓ)
    (γ:ℝ)(hGap:∀v:LondonAtomicH1Graph μ,v∈londonAtomicDirichlet μ ℓ→⟪v.1,u.1⟫_ℝ=0→
      γ*‖v.1‖^2≤londonNeutralShellEnergy μ W v-londonNeutralDirichletInf μ W ℓ*‖v.1‖^2)
    (f:E→ℝ)(hf:ContDiff ℝ 1 f){R:ℝ}(hR:R<ℓ)(hSupp:∀x:E,R≤‖x‖→f x=0):
    γ*((∫x:E,(f x)^2 ∂μ)-(∫x:E,u.1 x*f x ∂μ)^2)≤
      londonAtomicForm μ b f-(∫x:E,W x*(f x)^2 ∂μ)-londonNeutralDirichletInf μ W ℓ*(∫x:E,(f x)^2 ∂μ):=by
  have hFS:HasCompactSupport f:=HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) R) (fun x hx=>by
    rw [mem_closedBall,dist_zero_right];by_contra h;exact hx (hSupp x (le_of_not_ge h)))
  let v:=londonAtomicLiteralGraph μ f hf hFS
  have hv:v∈londonAtomicDirichlet μ ℓ:=london_atomic_dirichlet_core_mem μ ℓ R hR f hf hFS hSupp
  have H:=actual_london_neutral_full_local_gap μ hDim W hW hd hB ℓ u hu hMu hE γ hGap v hv
  have hF:∀ᵐx ∂μ,v.1 x=f x:=(hf.continuous.memLp_of_hasCompactSupport hFS).coeFn_toLp
  have hMass:‖v.1‖^2=(∫x:E,(f x)^2 ∂μ):=by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF] with x hx;rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have hPair:⟪u.1,v.1⟫_ℝ=(∫x:E,u.1 x*f x ∂μ):=by
    rw [←london_l2_mass_pairing μ]
    apply integral_congr_ae
    filter_upwards [hF] with x hx;rw [hx]
  have hShell:londonNeutralShellEnergy μ W v=
      londonAtomicForm μ b f-(∫x:E,W x*(f x)^2 ∂μ):=by
    unfold londonNeutralShellEnergy
    rw [london_atomic_literal_energy μ hDim b f hf hFS]
    congr 1
    apply integral_congr_ae
    filter_upwards [hF] with x hx;rw [hx]
  rw [hMass,hPair,hShell] at H
  exact H

#print axioms actual_london_neutral_full_local_gap
#print axioms actual_london_neutral_literal_local_gap
end
end LondonLower
