import LondonActualNeutralExponentialTrial
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

def londonNeutralDirichletInf (W:E→ℝ)(ℓ:ℝ):ℝ:=
  sInf (londonVariationalValues (londonAtomicDirichlet μ ℓ) (ContinuousLinearMap.fst ℝ (Lp ℝ 2 μ) (Lp E 2 μ)) (londonNeutralShellEnergy μ W))
def londonNeutralTrialBound (R:ℝ):ℝ:=(32/R^2)*londonAtomicTail (R/2)/(1-londonAtomicTail (R/2))

lemma london_neutral_energy_smul (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x:E,0≤W x ∧ W x≤δ)
    (a:ℝ)(u:LondonAtomicH1Graph μ):
    londonNeutralShellEnergy μ W (a•u)=a^2*londonNeutralShellEnergy μ W u:=by
  unfold londonNeutralShellEnergy londonAtomicGraphEnergy
  rw [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [←london_neutral_shell_weight_norm μ W hW hδ hB,←london_neutral_shell_weight_norm μ W hW hδ hB]
  change _-‖londonNeutralShellWeightCLM μ W hW hδ hB (a•u.1)‖^2=_
  rw [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma london_atomic_tail_tendsto:Tendsto londonAtomicTail atTop (𝓝 0):=by
  have H:=actual_london_hydrogen_radial_limit.const_mul (-4)
  convert H using 1
  · funext r
    unfold londonAtomicTail londonHydrogenRadialPrimitive
    ring
  · ring

lemma london_neutral_trial_bound_tendsto:Tendsto londonNeutralTrialBound atTop (𝓝 0):=by
  have hHalf:Tendsto (fun R:ℝ=>R/2) atTop atTop:=by
    convert (tendsto_const_mul_atTop_of_pos (by norm_num:0<(1/2:ℝ))).2 tendsto_id using 1
    funext R;simp;ring
  have hT:=london_atomic_tail_tendsto.comp hHalf
  have hInv:Tendsto (fun R:ℝ=>32/R^2) atTop (𝓝 0):=by
    have hX:Tendsto (fun R:ℝ=>R^2) atTop atTop:=tendsto_pow_atTop (by norm_num:2≠0)
    have H:=(tendsto_inv_atTop_zero.comp hX).const_mul 32
    simpa [div_eq_mul_inv] using H
  have H:=(hInv.mul hT).div (tendsto_const_nhds.sub hT) (by norm_num:1-0≠(0:ℝ))
  simpa [londonNeutralTrialBound,Function.comp_def] using H

/-- For the actual local Dirichlet Coulomb operator with a bounded nonnegative
shell subtraction, the shifted minimum exists, is simple, is exponentially
close to the uncut atomic energy, and has a uniform strictly positive
orthogonal gap. The shell vanishes in the inner ball. All estimates use the
physical hydrogen tail; no local spectral gap parameter is assumed. -/
theorem actual_london_neutral_local_gap (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃γ:ℝ,0<γ ∧ ∀W:E→ℝ,Measurable W→∀δ:ℝ,0≤δ→δ≤γ/8→(∀x:E,0≤W x ∧ W x≤δ)→
      ∀(R ℓ r:ℝ),0<R→2*R<ℓ→0≤r→(∀x:E,‖x‖≤r→W x=0)→londonAtomicTail (R/2)<1→
      londonNeutralTrialBound R+2*δ*londonAtomicTail r≤γ/12→
      let e:=londonNeutralDirichletInf μ W ℓ
      let g:=londonAtomicGroundL2 μ hDim
      let Δ:=londonNeutralTrialBound R+2*δ*londonAtomicTail r
      ∃u:LondonAtomicH1Graph μ,u∈londonAtomicDirichlet μ ℓ ∧ ‖u.1‖=1 ∧
        londonNeutralShellEnergy μ W u=e ∧ 0<⟪u.1,g⟫_ℝ ∧
        -2*δ*londonAtomicTail r≤e ∧ e≤londonNeutralTrialBound R ∧
        ‖u.1-g‖^2≤4*Δ/γ ∧
        (∀v:LondonAtomicH1Graph μ,v∈londonAtomicDirichlet μ ℓ→‖v.1‖=1→
          londonNeutralShellEnergy μ W v=e→0<⟪v.1,g⟫_ℝ→u=v) ∧
        (∀v:LondonAtomicH1Graph μ,v∈londonAtomicDirichlet μ ℓ→⟪v.1,u.1⟫_ℝ=0→
          (γ/4)*‖v.1‖^2≤londonNeutralShellEnergy μ W v-e*‖v.1‖^2):=by
  obtain ⟨γ1,hγ1,hMin⟩:=actual_london_neutral_dirichlet_minimum μ hDim b
  obtain ⟨γ2,hγ2,hGap⟩:=actual_london_atomic_shell_energy_bound μ hDim b
  let γ:=min γ1 γ2
  have hγ:0<γ:=lt_min hγ1 hγ2
  have hγA:γ≤γ1:=min_le_left _ _
  have hγB:γ≤γ2:=min_le_right _ _
  refine ⟨γ,hγ,?_⟩
  intro W hW δ hδ hδγ hB R ℓ r hR hL hr hInner hTail hΔ e g Δ
  have hTnon:0≤londonAtomicTail r:=by unfold londonAtomicTail;positivity
  have hN:0≤londonNeutralTrialBound R:=by
    unfold londonNeutralTrialBound londonAtomicTail
    apply div_nonneg
    · positivity
    · exact sub_nonneg.mpr hTail.le
  have hSmall:londonNeutralTrialBound R<γ1/4:=by
    have H:0≤2*δ*londonAtomicTail r:=by positivity
    linarith only [hΔ,H,hγA,hγ]
  obtain ⟨t,ht,hMt,hQt⟩:=actual_london_dirichlet_exponential_trial μ hDim hR hL hTail
  change londonAtomicGraphEnergy μ t≤londonNeutralTrialBound R at hQt
  have hδ1:δ≤γ1/8:=by linarith only [hδγ,hγA]
  have hδ2:δ≤γ2/4:=by linarith only [hδγ,hγB,hγ2]
  obtain ⟨u0,hu0,hMu0,hQu0,ha0,hUnique⟩:=hMin W hW δ hδ hδ1 hB ℓ ⟨t,ht,hMt,hQt.trans_lt hSmall⟩
  change londonNeutralShellEnergy μ W u0=e at hQu0
  let a:=londonNeutralGroundCoeffCLM μ hDim
  have ha0':a u0≠0:=ha0
  let c:ℝ:=if 0<a u0 then 1 else -1
  have hcabs:|c|=1:=by unfold c;split <;> norm_num
  have hc2:c^2=1:=by rw [←sq_abs,hcabs];norm_num
  have hc0:c≠0:=by intro HH;simp [HH] at hcabs
  let u:=c•u0
  have hu:u∈londonAtomicDirichlet μ ℓ:=(londonAtomicDirichlet μ ℓ).smul_mem _ hu0
  have hMu:‖u.1‖=1:=by change ‖c•u0.1‖=1;rw [norm_smul,Real.norm_eq_abs,hcabs,hMu0,mul_one]
  have hQu:londonNeutralShellEnergy μ W u=e:=by
    unfold u
    rw [london_neutral_energy_smul μ W hW hδ hB,hc2,one_mul,hQu0]
  have ha:0<a u:=by
    unfold u
    rw [map_smul,smul_eq_mul]
    unfold c
    split <;> rename_i H
    · simpa using H
    · simp only [neg_mul,one_mul]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt H) ha0')
  have hUa:0<⟪u.1,g⟫_ℝ:=by exact (london_neutral_ground_coeff_apply μ hDim u) ▸ ha
  have hGroundShell:=actual_london_atomic_shell_ground_tail μ hDim W hW hδ hr hB hInner
  have hPhysical(v:LondonAtomicH1Graph μ)(hv:v∈londonAtomicDirichlet μ ℓ):
      (γ/2)*londonAtomicExcitedMass μ hDim v.1-2*δ*londonAtomicTail r*‖v.1‖^2≤londonNeutralShellEnergy μ W v:=by
    have H:=hGap W hW δ hδ hδ2 hB v (london_atomic_dirichlet_in_atomic μ ℓ v hv)
    have hExc:0≤londonAtomicExcitedMass μ hDim v.1:=by rw [←london_atomic_projection_excited_identity μ hDim];positivity
    have hP:=mul_le_mul_of_nonneg_right (show γ/2≤γ2/2 by linarith) hExc
    have hG:=mul_le_mul_of_nonneg_right hGroundShell (sq_nonneg ‖v.1‖)
    unfold londonNeutralShellEnergy
    change _≤londonAtomicGraphEnergy μ v-londonAtomicShellExpectation μ W v.1
    have hGT:δ*(2*r^2+2*r+1)*Real.exp (-2*r)=δ*londonAtomicTail r:=by unfold londonAtomicTail;ring
    rw [hGT] at hG
    linarith only [H,hP,hG]
  have hBdd:BddBelow (londonVariationalValues (londonAtomicDirichlet μ ℓ) (ContinuousLinearMap.fst ℝ (Lp ℝ 2 μ) (Lp E 2 μ)) (londonNeutralShellEnergy μ W)):=by
    refine ⟨-δ,?_⟩
    intro x hx
    obtain ⟨v,hv,hMv,hQv⟩:=hx
    change ‖v.1‖=1 at hMv
    rw [←hQv]
    unfold londonNeutralShellEnergy
    have H:0≤londonAtomicGraphEnergy μ v:=by unfold londonAtomicGraphEnergy;positivity
    have G:=(london_neutral_shell_expectation_bounds μ W hW hδ hB v.1).2
    rw [hMv,one_pow,mul_one] at G
    linarith only [H,G]
  have heU:e≤londonNeutralTrialBound R:=by
    have H:e≤londonNeutralShellEnergy μ W t:=csInf_le hBdd ⟨t,ht,hMt,rfl⟩
    have hS:0≤londonAtomicShellExpectation μ W t.1:=(london_neutral_shell_expectation_bounds μ W hW hδ hB t.1).1
    unfold londonNeutralShellEnergy at H
    linarith only [H,hS,hQt]
  have hExcU:=hPhysical u hu
  rw [hQu,hMu,one_pow,mul_one] at hExcU
  have hExc0:0≤londonAtomicExcitedMass μ hDim u.1:=by rw [←london_atomic_projection_excited_identity μ hDim];positivity
  have hExcA:0≤(γ/2)*londonAtomicExcitedMass μ hDim u.1:=mul_nonneg (by positivity) hExc0
  have heL:-2*δ*londonAtomicTail r≤e:=by linarith only [hExcU,hExcA]
  have hExcBound:londonAtomicExcitedMass μ hDim u.1≤2*Δ/γ:=by
    apply (le_div_iff₀ hγ).2
    unfold Δ
    linarith only [hExcU,heU]
  have hg:‖g‖=1:=london_atomic_ground_l2_norm μ hDim
  have hUa1:⟪u.1,g⟫_ℝ≤1:=by
    have H:=real_inner_le_norm u.1 g
    rw [hMu,hg,mul_one] at H
    exact H
  have hDist:‖u.1-g‖^2≤4*Δ/γ:=by
    rw [norm_sub_sq_real,hMu,hg]
    have H: londonAtomicExcitedMass μ hDim u.1=1-⟪u.1,g⟫_ℝ^2:=by
      unfold londonAtomicExcitedMass
      rw [hMu,one_pow]
    have hS:=mul_le_mul_of_nonneg_right hUa1 hUa.le
    have H1:1-⟪u.1,g⟫_ℝ≤londonAtomicExcitedMass μ hDim u.1:=by rw [H];nlinarith only [hS]
    calc
      _≤2*londonAtomicExcitedMass μ hDim u.1:=by nlinarith only [H1]
      _≤2*(2*Δ/γ):=mul_le_mul_of_nonneg_left hExcBound (by norm_num)
      _=_:=by ring
  have hUq(v:LondonAtomicH1Graph μ)(hv:v∈londonAtomicDirichlet μ ℓ)(hMv:‖v.1‖=1)
      (hQv:londonNeutralShellEnergy μ W v=e)(haV:0<⟪v.1,g⟫_ℝ):u=v:=by
    have haV':0<a v:=by simpa only [a,london_neutral_ground_coeff_apply] using haV
    obtain ⟨hNV,hSame⟩:=hUnique v hv hMv hQv
    have hS:(a u0)⁻¹•u0=(a v)⁻¹•v:=hSame
    have hAbs:|(a u0)⁻¹|=|(a v)⁻¹|:=by
      have HH:=congrArg (fun z:LondonAtomicH1Graph μ=>‖z.1‖) hS
      change ‖(a u0)⁻¹•u0.1‖=‖(a v)⁻¹•v.1‖ at HH
      rw [norm_smul,norm_smul,hMu0,hMv,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs] at HH
      exact HH
    have hAeq:|a u0|=a v:=by
      rw [abs_inv,abs_inv,abs_of_pos haV'] at hAbs
      exact inv_injective hAbs
    have hCa:c= a v/(a u0):=by
      rw [←hAeq]
      unfold c
      split <;> rename_i H
      · rw [abs_of_pos H,div_self ha0']
      · rw [abs_of_nonpos (le_of_not_gt H),neg_div,div_self ha0']
    have HH:=congrArg (fun z:LondonAtomicH1Graph μ=>(a v)•z) hS
    change (a v)•((a u0)⁻¹•u0)=(a v)•((a v)⁻¹•v) at HH
    rw [smul_smul,smul_smul,mul_inv_cancel₀ haV'.ne',one_smul] at HH
    simpa only [u,hCa,div_eq_mul_inv] using HH
  refine ⟨u,hu,hMu,hQu,hUa,heL,heU,hDist,hUq,?_⟩
  intro v hv hOrth
  have hInnerEq:⟪v.1,g⟫_ℝ=⟪v.1,g-u.1⟫_ℝ:=by rw [inner_sub_right,hOrth,sub_zero]
  have hAbs:=abs_real_inner_le_norm v.1 (g-u.1)
  rw [←hInnerEq,norm_sub_rev] at hAbs
  have hP:=pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  rw [sq_abs,mul_pow] at hP
  have hCross:⟪v.1,g⟫_ℝ^2≤‖v.1‖^2*(4*Δ/γ):=hP.trans (mul_le_mul_of_nonneg_left hDist (sq_nonneg _))
  have H:=hPhysical v hv
  unfold londonAtomicExcitedMass at H
  change (γ/2)*(‖v.1‖^2-⟪v.1,g⟫_ℝ^2)-2*δ*londonAtomicTail r*‖v.1‖^2≤_ at H
  have hP1:=mul_le_mul_of_nonneg_left hCross (show 0≤γ/2 by positivity)
  have hEq:(γ/2)*(‖v.1‖^2*(4*Δ/γ))=2*Δ*‖v.1‖^2:=by field_simp [hγ.ne'];ring
  rw [hEq] at hP1
  have hE:=mul_le_mul_of_nonneg_right heU (sq_nonneg ‖v.1‖)
  have hΔ' : 3*Δ≤γ/4:=by unfold Δ;linarith only [hΔ]
  have hD:=mul_le_mul_of_nonneg_right hΔ' (sq_nonneg ‖v.1‖)
  have hDE:Δ=londonNeutralTrialBound R+2*δ*londonAtomicTail r:=rfl
  nlinarith only [H,hP1,hE,hD,congrArg (fun x:ℝ=>x*‖v.1‖^2) hDE]

#print axioms actual_london_neutral_local_gap
end
end LondonLower
