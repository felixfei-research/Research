import LondonActualNeutralUniformFamily
import LondonActualAssignmentLower
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 23000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

lemma london_atomic_tail_exponential_weight {c k:ℝ}(hc:0<c)(hk:k<2/c):
    Tendsto (fun L:ℝ=>Real.exp (k*L)*londonAtomicTail (L/c)) atTop (𝓝 0):=by
  let d:=2/c-k
  have hd:0<d:=sub_pos.mpr hk
  have hAt:Tendsto (fun L:ℝ=>d*L) atTop atTop:=(tendsto_const_mul_atTop_of_pos hd).2 tendsto_id
  have H2:Tendsto (fun L:ℝ=>(d*L)^2*Real.exp (-(d*L))) atTop (𝓝 0):=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hAt
  have H1:Tendsto (fun L:ℝ=>(d*L)*Real.exp (-(d*L))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,pow_one] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hAt
  have H0:Tendsto (fun L:ℝ=>Real.exp (-(d*L))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,pow_zero,one_mul] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hAt
  have H:=((H2.const_mul (2/(c*d)^2)).add (H1.const_mul (2/(c*d)))).add H0
  convert H using 1
  · funext L
    unfold londonAtomicTail
    have hExp:Real.exp (k*L)*Real.exp (-2*(L/c))=Real.exp (-(d*L)):=by
      rw [←Real.exp_add]
      congr 1
      unfold d
      ring
    rw [show Real.exp (k*L)*((2*(L/c)^2+2*(L/c)+1)*Real.exp (-2*(L/c)))=
        (2*(L/c)^2+2*(L/c)+1)*(Real.exp (k*L)*Real.exp (-2*(L/c))) by ring,hExp]
    field_simp [hc.ne',hd.ne']
    <;> ring
  · simp

lemma london_atomic_logcell_weighted_error_limit (C:ℝ):
    Tendsto (fun L:ℝ=>Real.exp (L/4)*londonNeutralWeightedFamilyError C L) atTop (𝓝 0):=by
  have H6:=london_atomic_tail_exponential_weight (c:=6) (k:=1/4) (by norm_num) (by norm_num)
  have H2:=london_atomic_tail_exponential_weight (c:=2) (k:=1/4) (by norm_num) (by norm_num)
  have hT:=london_atomic_tail_scaled (show 0<(6:ℝ) by norm_num)
  have H:=((H6.const_mul 288).div (tendsto_const_nhds.sub hT) (show (1:ℝ)-0≠0 by norm_num)).add (H2.const_mul (2*C))
  convert H using 1
  · funext L
    unfold londonNeutralWeightedFamilyError
    simp only [Pi.div_apply]
    rw [show (1/4:ℝ)*L=L/4 by ring]
    ring
  · norm_num

/-- The true shifted neutral atomic minimum for physical logarithmic
Dirichlet cells contributes o(s⁻⁶), uniformly over all bounded radial
shells; this is the relative London-scale error, not an O(N) error. -/
theorem actual_london_logcell_baseline (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (C:ℝ)(hC:0≤C)(ε:ℝ)(hε:0<ε):
    ∃s₀:ℝ,1<s₀ ∧ ∀s:ℝ,s₀≤s→
      let L:=24*Real.log s
      ∀W:E→ℝ,Measurable W→
        (∀x:E,0≤W x ∧ W x≤C/L^2)→(∀x:E,‖x‖≤L/2→W x=0)→
        |londonNeutralDirichletInf μ W L|≤ε*(s^6)⁻¹:=by
  obtain ⟨γ,hγ,hG⟩:=actual_london_neutral_local_gap μ hDim b
  have hErrEv:∀ᶠL:ℝ in atTop,londonNeutralWeightedFamilyError C L<γ/12:=
    (london_neutral_weighted_family_error_limit C).eventually (gt_mem_nhds (by positivity))
  have hRelEv:∀ᶠL:ℝ in atTop,Real.exp (L/4)*londonNeutralWeightedFamilyError C L<ε:=
    (london_atomic_logcell_weighted_error_limit C).eventually (gt_mem_nhds hε)
  have hTailEv:∀ᶠL:ℝ in atTop,londonAtomicTail (L/6)<1:=
    (london_atomic_tail_scaled (show 0<(6:ℝ) by norm_num)).eventually (gt_mem_nhds zero_lt_one)
  have hδlim:Tendsto (fun L:ℝ=>C/L^2) atTop (𝓝 0):=by
    have hX:Tendsto (fun L:ℝ=>L^2) atTop atTop:=tendsto_pow_atTop (by norm_num:2≠0)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hX).const_mul C
  have hδEv:∀ᶠL:ℝ in atTop,C/L^2<γ/8:=hδlim.eventually (gt_mem_nhds (by positivity))
  have hAll:∀ᶠL:ℝ in atTop,1≤L ∧ londonNeutralWeightedFamilyError C L<γ/12 ∧
      Real.exp (L/4)*londonNeutralWeightedFamilyError C L<ε ∧
      londonAtomicTail (L/6)<1 ∧ C/L^2<γ/8:=by
    filter_upwards [eventually_ge_atTop (1:ℝ),hErrEv,hRelEv,hTailEv,hδEv] with L hL hE hR hT hD
    exact ⟨hL,hE,hR,hT,hD⟩
  have hLog:Tendsto (fun s:ℝ=>24*Real.log s) atTop atTop:=(tendsto_const_mul_atTop_of_pos (by norm_num:0<(24:ℝ))).2 Real.tendsto_log_atTop
  have hAllS:=hLog.eventually hAll
  have hSEv:∀ᶠs:ℝ in atTop,2≤s ∧ 1≤24*Real.log s ∧ londonNeutralWeightedFamilyError C (24*Real.log s)<γ/12 ∧
      Real.exp ((24*Real.log s)/4)*londonNeutralWeightedFamilyError C (24*Real.log s)<ε ∧
      londonAtomicTail ((24*Real.log s)/6)<1 ∧ C/(24*Real.log s)^2<γ/8:=by
    filter_upwards [eventually_ge_atTop (2:ℝ),hAllS] with s hs hA
    exact ⟨hs,hA⟩
  obtain ⟨s₀,h₀⟩:=eventually_atTop.1 hSEv
  refine ⟨max 2 s₀, (by linarith only [le_max_left (2:ℝ) s₀]),?_⟩
  intro s hs L W hWM hB hInner
  obtain ⟨hs2,hL1,hErr,hRel,hTail,hδ⟩:=h₀ s ((le_max_right _ _).trans hs)
  change 1≤L at hL1
  change londonNeutralWeightedFamilyError C L<γ/12 at hErr
  change Real.exp (L/4)*londonNeutralWeightedFamilyError C L<ε at hRel
  change londonAtomicTail (L/6)<1 at hTail
  change C/L^2<γ/8 at hδ
  have hspos:0<s:=by linarith
  have hL:0<L:=zero_lt_one.trans_le hL1
  let R:=L/3
  let r:=L/2
  let δ:=C/L^2
  let Δ:=londonNeutralTrialBound R+2*δ*londonAtomicTail r
  have hR:0<R:=by unfold R;positivity
  have hr:0≤r:=by unfold r;positivity
  have hT:londonAtomicTail (R/2)<1:=by unfold R;rw [show L/3/2=L/6 by ring];exact hTail
  have hA:0≤londonNeutralTrialBound R:=by
    unfold londonNeutralTrialBound londonAtomicTail
    apply div_nonneg
    · positivity
    · exact sub_nonneg.mpr hT.le
  have hB':0≤2*δ*londonAtomicTail r:=by unfold δ londonAtomicTail;positivity
  have hD:0≤Δ:=add_nonneg hA hB'
  have hI:L^2*Δ=londonNeutralWeightedFamilyError C L:=london_neutral_family_error_identity C L hL
  have hDLE:Δ≤londonNeutralWeightedFamilyError C L:=by
    rw [←hI]
    have H:=mul_le_mul_of_nonneg_right (show 1≤L^2 by nlinarith only [hL1,sq_nonneg (L-1)]) hD
    linarith only [H]
  obtain ⟨u,hu,hm,hQ,hgnd,heL,heU,hDist,hUniq,hSpec⟩:=hG W hWM δ (by unfold δ;positivity) hδ.le hB R L r hR
    (by unfold R;linarith only [hL]) hr hInner hT (hDLE.trans hErr.le)
  let e:=londonNeutralDirichletInf μ W L
  change -2*δ*londonAtomicTail r≤e at heL
  change e≤londonNeutralTrialBound R at heU
  have he:|e|≤Δ:=by
    apply abs_le.mpr
    unfold Δ
    constructor <;> linarith only [heL,heU,hA,hB']
  have H:=mul_le_mul_of_nonneg_left (he.trans hDLE) (Real.exp_pos (L/4)).le
  have hExp:Real.exp (L/4)=s^6:=by
    unfold L
    rw [show 24*Real.log s/4=(6:ℕ)*Real.log s by push_cast;ring,Real.exp_nat_mul,Real.exp_log hspos]
  rw [hExp] at H hRel
  apply (le_mul_inv_iff₀ (by positivity:s^6>0)).2
  nlinarith only [H,hRel]

#print axioms actual_london_logcell_baseline
end
end LondonLower
