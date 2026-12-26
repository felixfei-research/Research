import LondonActualAtomicDirichletDomain
import LondonVariationalIsolatedMinimum
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 20000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

def londonNeutralShellEnergy (W:E→ℝ)(u:LondonAtomicH1Graph μ):ℝ:=
  londonAtomicGraphEnergy μ u-londonAtomicShellExpectation μ W u.1

def londonNeutralShellWeightCLM (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x:E,0≤W x ∧ W x≤δ):
    Lp ℝ 2 μ→L[ℝ] Lp ℝ 2 μ:=
  londonBoundedScalarCLM μ (fun x:E=>Real.sqrt (W x)) (Real.continuous_sqrt.measurable.comp hW)
    (Real.sqrt_nonneg δ) (fun x=>by rw [abs_of_nonneg (Real.sqrt_nonneg _)];exact Real.sqrt_le_sqrt (hB x).2)

lemma london_neutral_shell_weight_norm (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x:E,0≤W x ∧ W x≤δ)(u:Lp ℝ 2 μ):
    ‖londonNeutralShellWeightCLM μ W hW hδ hB u‖^2=londonAtomicShellExpectation μ W u:=by
  unfold londonNeutralShellWeightCLM londonAtomicShellExpectation
  change ‖londonBoundedScalarL2 μ (fun x:E=>Real.sqrt (W x)) (Real.continuous_sqrt.measurable.comp hW) (C:=Real.sqrt δ) (Real.sqrt_nonneg δ) (fun x=>by rw [abs_of_nonneg (Real.sqrt_nonneg _)];exact Real.sqrt_le_sqrt (hB x).2) u‖^2=_
  unfold londonBoundedScalarL2
  rw [london_atomic_l2_norm_sq μ]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,sq_abs,sq_abs,Real.sq_sqrt (hB x).1]

lemma london_neutral_shell_expectation_bounds (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x:E,0≤W x ∧ W x≤δ)(u:Lp ℝ 2 μ):
    0≤londonAtomicShellExpectation μ W u ∧ londonAtomicShellExpectation μ W u≤δ*‖u‖^2:=by
  unfold londonAtomicShellExpectation
  refine ⟨integral_nonneg (fun x=>mul_nonneg (hB x).1 (sq_nonneg _)),?_⟩
  have H:=integral_mono (london_atomic_shell_integrable μ W hW hδ hB u) ((Lp.memLp u).integrable_sq.const_mul δ)
    (fun x=>mul_le_mul_of_nonneg_right (hB x).2 (sq_nonneg (u x)))
  rw [integral_const_mul,london_atomic_norm_coe_sq μ u] at H
  exact H

def londonNeutralGroundCoeffCLM (hDim:Module.finrank ℝ E=3):LondonAtomicH1Graph μ→L[ℝ] ℝ:=
    (innerSL ℝ (londonAtomicGroundL2 μ hDim)).comp (ContinuousLinearMap.fst ℝ (Lp ℝ 2 μ) (Lp E 2 μ))

lemma london_neutral_ground_coeff_apply (hDim:Module.finrank ℝ E=3)(u:LondonAtomicH1Graph μ):
    londonNeutralGroundCoeffCLM μ hDim u=⟪u.1,londonAtomicGroundL2 μ hDim⟫_ℝ:=by
  change ⟪londonAtomicGroundL2 μ hDim,u.1⟫_ℝ=⟪u.1,londonAtomicGroundL2 μ hDim⟫_ℝ
  exact real_inner_comm _ _

/-- Actual neutral Dirichlet ground existence and simple ground
minimizer, obtained through the proven nonsharp full atomic gap and
the variational coefficient-kernel isolation principle. The only
extra input is an actual low-energy trial in the physical domain. -/
theorem actual_london_neutral_dirichlet_minimum (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃γ:ℝ,0<γ ∧ ∀W:E→ℝ,Measurable W→∀δ:ℝ,0≤δ→δ≤γ/8→
      (∀x:E,0≤W x ∧ W x≤δ)→∀ℓ:ℝ,
      (∃u:LondonAtomicH1Graph μ,u∈londonAtomicDirichlet μ ℓ ∧ ‖u.1‖=1 ∧ londonAtomicGraphEnergy μ u<γ/4)→
      let Q:=londonNeutralShellEnergy μ W
      let a:=londonNeutralGroundCoeffCLM μ hDim
      let e:=sInf (londonVariationalValues (londonAtomicDirichlet μ ℓ) (ContinuousLinearMap.fst ℝ (Lp ℝ 2 μ) (Lp E 2 μ)) Q)
      ∃u:LondonAtomicH1Graph μ,u∈londonAtomicDirichlet μ ℓ ∧ ‖u.1‖=1 ∧ Q u=e ∧ a u≠0 ∧
        ∀v:LondonAtomicH1Graph μ,v∈londonAtomicDirichlet μ ℓ→‖v.1‖=1→Q v=e→a v≠0 ∧ (a u)⁻¹•u=(a v)⁻¹•v:=by
  obtain ⟨γ,hγ,hGap⟩:=actual_london_closed_atomic_positive_gap μ hDim b
  refine ⟨γ,hγ,?_⟩
  intro W hW δ hδ hδγ hB ℓ hTrial Q a e
  let V:=londonAtomicDirichlet μ ℓ
  let L:=ContinuousLinearMap.fst ℝ (Lp ℝ 2 μ) (Lp E 2 μ)
  let M:LondonAtomicH1Graph μ→L[ℝ] Lp ℝ 2 μ:=(londonNeutralShellWeightCLM μ W hW hδ hB).comp L
  let D:=londonAtomicCovCLM μ
  have hQ(u:LondonAtomicH1Graph μ):Q u=‖D u‖^2/2-‖M u‖^2:=by
    unfold Q londonNeutralShellEnergy londonAtomicGraphEnergy M D
    rw [ContinuousLinearMap.comp_apply,london_neutral_shell_weight_norm μ W hW hδ hB]
    rfl
  have hQc:Continuous Q:=by
    have hE:Q=(fun u=>‖D u‖^2/2-‖M u‖^2):=funext hQ
    rw [hE]
    exact (D.continuous.norm.pow 2 |>.div_const 2).sub (M.continuous.norm.pow 2)
  have hInject(u:LondonAtomicH1Graph μ)(hu:u∈V)(hL:L u=0):u=0:=by
    have hU:=london_atomic_dirichlet_in_atomic μ ℓ u hu
    have h0:(0:LondonAtomicH1Graph μ)∈londonAtomicClosedH1Set μ:=london_atomic_dirichlet_in_atomic μ ℓ 0 V.zero_mem
    exact actual_london_atomic_graph_unique_gradient μ hDim u 0 hU h0 hL
  have ha(u:LondonAtomicH1Graph μ):|a u|≤‖L u‖:=by
    rw [london_neutral_ground_coeff_apply μ hDim]
    simpa [london_atomic_ground_l2_norm μ hDim] using abs_real_inner_le_norm u.1 (londonAtomicGroundL2 μ hDim)
  have hHom(t:ℝ)(u:LondonAtomicH1Graph μ):Q (t•u)=t^2*Q u:=by
    rw [hQ,hQ,D.map_smul,M.map_smul,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  have hPar(u v:LondonAtomicH1Graph μ):Q (u+v)+Q (u-v)=2*Q u+2*Q v:=by
    simp_rw [hQ,D.map_add,D.map_sub,M.map_add,M.map_sub,norm_add_sq_real,norm_sub_sq_real]
    ring
  have hLo(u:LondonAtomicH1Graph μ)(hu:u∈V):(γ/2)*‖L u‖^2-γ*(a u)^2≤Q u:=by
    have hGap:=hGap u (london_atomic_dirichlet_in_atomic μ ℓ u hu)
    have H:=(london_neutral_shell_expectation_bounds μ W hW hδ hB u.1).2
    unfold Q londonNeutralShellEnergy
    rw [london_neutral_ground_coeff_apply μ hDim]
    change (γ/2)*‖u.1‖^2-γ*⟪u.1,londonAtomicGroundL2 μ hDim⟫_ℝ^2≤_
    have HH:=mul_le_mul_of_nonneg_right hδγ (sq_nonneg ‖u.1‖)
    nlinarith only [hGap,H,HH,hγ,sq_nonneg ‖u.1‖]
  let C:ℝ:=1/(8*(1+1/γ))
  have hC:0<C:=by unfold C;positivity
  have hKer(u:LondonAtomicH1Graph μ)(hu:u∈V)(h0:a u=0)(τ:ℝ)(hτ:τ≤(γ/2)/2):
      C*‖u‖^2≤Q u-τ*‖L u‖^2:=by
    have hG:=hGap u (london_atomic_dirichlet_in_atomic μ ℓ u hu)
    rw [london_neutral_ground_coeff_apply μ hDim] at h0
    rw [h0,zero_pow (by norm_num:2≠0),sub_zero] at hG
    have hPos:0≤londonAtomicGraphEnergy μ u:=by unfold londonAtomicGraphEnergy;positivity
    have H:=(london_neutral_shell_expectation_bounds μ W hW hδ hB u.1).2
    have hτδ:=mul_le_mul_of_nonneg_right (show δ+τ≤γ/2 by linarith only [hδγ,hτ,hγ]) (sq_nonneg ‖u.1‖)
    have hLow:londonAtomicGraphEnergy μ u/2≤Q u-τ*‖L u‖^2:=by
      unfold Q londonNeutralShellEnergy
      change _≤_ - τ*‖u.1‖^2
      nlinarith only [H,hG,hτδ]
    have hM:‖u.1‖^2≤londonAtomicGraphEnergy μ u/γ:=(le_div_iff₀ hγ).2 (by linarith only [hG])
    have hNorm:‖u‖^2≤‖u.1‖^2+‖u.2‖^2:=by
      rw [Prod.norm_def]
      rcases le_total ‖u.1‖ ‖u.2‖ with H|H
      · rw [max_eq_right H];nlinarith [sq_nonneg ‖u.1‖]
      · rw [max_eq_left H];nlinarith [sq_nonneg ‖u.2‖]
    have hCo:=(actual_london_atomic_graph_coercive μ u).1
    have HH:‖u‖^2≤4*(1+1/γ)*londonAtomicGraphEnergy μ u:=by
      calc
        _≤4*(londonAtomicGraphEnergy μ u+‖u.1‖^2):=by linarith only [hNorm,hCo]
        _≤4*(londonAtomicGraphEnergy μ u+londonAtomicGraphEnergy μ u/γ):=by linarith only [hM]
        _=_:=by ring
    have Hs:=mul_le_mul_of_nonneg_left HH hC.le
    have hCE:C*(4*(1+1/γ)*londonAtomicGraphEnergy μ u)=londonAtomicGraphEnergy μ u/2:=by
      unfold C
      field_simp [hγ.ne',show 0<1+1/γ by positivity]
      ring
    exact (Hs.trans_eq hCE).trans hLow
  have hT:∃u:LondonAtomicH1Graph μ,u∈V ∧ ‖L u‖=1 ∧ Q u<(γ/2)/2:=by
    obtain ⟨u,hu,hM,hQ⟩:=hTrial
    have H:0≤londonAtomicShellExpectation μ W u.1:=(london_neutral_shell_expectation_bounds μ W hW hδ hB u.1).1
    refine ⟨u,hu,hM,?_⟩
    unfold Q londonNeutralShellEnergy
    linarith only [hQ,H]
  exact london_variational_isolated_minimum V (london_atomic_dirichlet_closed μ ℓ) L a Q hQc hInject ha hHom hPar
    (show 0<γ/2 by positivity) hγ hC hLo hKer hT

#print axioms actual_london_neutral_dirichlet_minimum
end
end LondonLower
