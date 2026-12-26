import LondonActualPairAtomicFullGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

def londonHalfRepulsionMinorant (p:E×E):ℝ:=1/(2*(1+‖p.1-p.2‖))

lemma london_half_repulsion_minorant_bounds (p:E×E):0<londonHalfRepulsionMinorant p ∧ londonHalfRepulsionMinorant p≤1:=by
  unfold londonHalfRepulsionMinorant
  refine ⟨by positivity,?_⟩
  apply (div_le_one (by positivity)).2
  linarith only [norm_nonneg (p.1-p.2)]

lemma london_half_repulsion_minorant_cont:Continuous (londonHalfRepulsionMinorant:E×E→ℝ):=by
  unfold londonHalfRepulsionMinorant
  exact continuous_const.div (continuous_const.mul (continuous_const.add (continuous_fst.sub continuous_snd).norm)) (fun _=>by positivity)

lemma london_pair_diagonal_null (hDim:Module.finrank ℝ E=3):∀ᵐp:E×E ∂μ.prod μ,p.1≠p.2:=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  rw [ae_iff]
  have hD:MeasurableSet {p:E×E | ¬p.1≠p.2}:=by
    have H:MeasurableSet {p:E×E|p.1=p.2}:=(isClosed_eq (continuous_fst:Continuous (Prod.fst:E×E→E)) continuous_snd).measurableSet
    simpa only [not_not] using H
  rw [Measure.prod_apply hD]
  have H:∀x:E,Prod.mk x ⁻¹' {p:E×E | ¬p.1≠p.2}={x}:=by intro x;ext z;simp [Set.mem_preimage,eq_comm]
  simp_rw [H,measure_singleton,lintegral_zero]

/-- Genuine two-electron strict gap above −1 for the physical hydrogenic
one-body sum plus half electron Coulomb repulsion. First proved against
a positive bounded continuous minorant, so no projected pair
repulsion or helium gap is assumed. It applies even without using
Pauli and hence to every spin component. -/
theorem actual_london_two_electron_ionic_gap_minorant (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃ε:ℝ,0<ε ∧ ∀(ψ:E→E→ℝ),ContDiff ℝ 1 (fun p:E×E=>ψ p.1 p.2)→∀T:ℝ,0<T→
      (∀x z:E,T≤‖x‖→ψ x z=0)→(∀x z:E,T≤‖z‖→ψ x z=0)→
      ε*(∫p:E×E,(ψ p.1 p.2)^2 ∂μ.prod μ)≤
        londonPairAtomicForm μ b ψ+(∫p:E×E,londonHalfRepulsionMinorant p*(ψ p.1 p.2)^2 ∂μ.prod μ):=by
  obtain ⟨γ,hγ,hGap⟩:=actual_london_pair_atomic_full_gap μ hDim b
  let g:=londonHydrogenOrbital μ
  let G:=londonPairGroundProduct g
  let V:E×E→ℝ:=londonHalfRepulsionMinorant
  have hgM:Measurable g:=by unfold g londonHydrogenOrbital londonHydrogenRaw;fun_prop
  have hg:MemLp g 2 μ:=londonAtomicGroundMemLp μ hDim
  have hGN:(∫x:E,(g x)^2 ∂μ)=1:=(actual_london_hydrogen_normalized_density μ hDim).2.1
  have hG:=london_pair_ground_product_lp μ g hgM hg hGN
  have hGc:Continuous G:=by unfold G londonPairGroundProduct g londonHydrogenOrbital londonHydrogenRaw;fun_prop
  have hV:Continuous V:=london_half_repulsion_minorant_cont
  have hVb:∀p:E×E,0≤V p ∧ V p≤1:=fun p=>⟨(london_half_repulsion_minorant_bounds p).1.le,(london_half_repulsion_minorant_bounds p).2⟩
  have hVGI:Integrable (fun p:E×E=>V p*(G p)^2) (μ.prod μ):=hG.1.integrable_sq.bdd_mul hV.aestronglyMeasurable ⟨1,fun p=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (hVb p).1];exact (hVb p).2⟩
  let β:=∫p:E×E,V p*(G p)^2 ∂μ.prod μ
  have hβ:0<β:=by
    have H:0<G (0,0):=mul_pos ((actual_london_hydrogen_normalized_density μ hDim).2.2.1 0)
      ((actual_london_hydrogen_normalized_density μ hDim).2.2.1 0)
    exact integral_pos_of_integrable_nonneg_nonzero (hV.mul (hGc.pow 2)) hVGI (fun p=>mul_nonneg (hVb p).1 (sq_nonneg _))
      (mul_ne_zero (london_half_repulsion_minorant_bounds (0,0)).1.ne' (pow_ne_zero 2 H.ne'))
  let τ:=β/(4*(β+2))
  have hτ:0<τ:=by unfold τ;positivity
  let ε:=min (γ*τ) (β/4)
  have hε:0<ε:=lt_min (mul_pos hγ hτ) (by positivity)
  refine ⟨ε,hε,?_⟩
  intro ψ hψ T hT hL hR
  let F:=fun p:E×E=>ψ p.1 p.2
  let a:=londonPairGroundCoeff μ g F
  let m:=∫p:E×E,(F p)^2 ∂μ.prod μ
  let q:=m-a^2
  let U:=fun p:E×E=>F p-a*G p
  have hF:MemLp F 2 (μ.prod μ):=(actual_london_smooth_compact_pair_form_domain μ hDim ψ hψ hT.le hL hR b).1
  have hU:MemLp U 2 (μ.prod μ):=hF.sub (hG.1.const_mul a)
  have hDef:=actual_london_pair_ground_deficit μ g hgM hg hGN F hψ.continuous.measurable hF
  have hq:0≤q:=hDef.1
  have hqM:q≤m:=hDef.2.1
  have hQ:(∫p:E×E,(U p)^2 ∂μ.prod μ)=q:=hDef.2.2.1
  have hM:0≤m:=integral_nonneg (fun _=>sq_nonneg _)
  have hK:γ*q≤londonPairAtomicForm μ b ψ:=hGap ψ hψ T hT hL hR
  have hK0:0≤londonPairAtomicForm μ b ψ:=(mul_nonneg hγ.le hq).trans hK
  have hVFI:Integrable (fun p:E×E=>V p*(F p)^2) (μ.prod μ):=hF.integrable_sq.bdd_mul hV.aestronglyMeasurable ⟨1,fun p=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (hVb p).1];exact (hVb p).2⟩
  let v:=∫p:E×E,V p*(F p)^2 ∂μ.prod μ
  have hv0:0≤v:=integral_nonneg (fun p=>mul_nonneg (hVb p).1 (sq_nonneg _))
  have hPoint:∀p:E×E,(a^2/2)*(V p*(G p)^2)-(U p)^2≤V p*(F p)^2:=by
    intro p
    have H:(a^2/2)*(G p)^2-(U p)^2≤(F p)^2:=by
      unfold U
      nlinarith only [sq_nonneg (2*F p-a*G p)]
    have H1:=mul_le_mul_of_nonneg_left H (hVb p).1
    have H2:=mul_le_mul_of_nonneg_right (hVb p).2 (sq_nonneg (U p))
    nlinarith only [H1,H2]
  have hLow:=integral_mono ((hVGI.const_mul (a^2/2)).sub hU.integrable_sq) hVFI hPoint
  change (∫p:E×E,(a^2/2)*(V p*(G p)^2)-(U p)^2 ∂μ.prod μ)≤v at hLow
  rw [integral_sub (hVGI.const_mul (a^2/2)) hU.integrable_sq,integral_const_mul,hQ] at hLow
  change (a^2/2)*β-q≤v at hLow
  have hQeq:a^2=m-q:=by unfold q;ring
  rw [hQeq] at hLow
  change ε*m≤londonPairAtomicForm μ b ψ+v
  by_cases hx:τ*m≤q
  · have H1:=mul_le_mul_of_nonneg_left hx hγ.le
    have H2:=mul_le_mul_of_nonneg_right (min_le_left (γ*τ) (β/4)) hM
    linarith only [hK,hv0,H1,H2]
  · have h1:τ*(β/2+1)=β/8:=by
      unfold τ
      field_simp [show β+2≠0 by linarith]
      <;> ring
    have h2:=mul_le_mul_of_nonneg_right h1.le hM
    have h3:=mul_le_mul_of_nonneg_left (le_of_not_ge hx) (show 0≤β/2+1 by positivity)
    have h4:=mul_le_mul_of_nonneg_right (min_le_right (γ*τ) (β/4)) hM
    linarith only [hK0,hLow,h2,h3,h4,mul_nonneg hβ.le hM]

/-- The actual Coulomb half repulsion is at least the minorant off
the measure-zero collision diagonal. This yields the strict ionic
gap on the genuine physical two-electron form whenever defined. -/
theorem actual_london_two_electron_ionic_coulomb_gap (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃ε:ℝ,0<ε ∧ ∀(ψ:E→E→ℝ),ContDiff ℝ 1 (fun p:E×E=>ψ p.1 p.2)→∀T:ℝ,0<T→
      (∀x z:E,T≤‖x‖→ψ x z=0)→(∀x z:E,T≤‖z‖→ψ x z=0)→
      Integrable (fun p:E×E=>(1/2:ℝ)*‖p.1-p.2‖⁻¹*(ψ p.1 p.2)^2) (μ.prod μ)→
      ε*(∫p:E×E,(ψ p.1 p.2)^2 ∂μ.prod μ)≤
        londonPairAtomicForm μ b ψ+(∫p:E×E,(1/2:ℝ)*‖p.1-p.2‖⁻¹*(ψ p.1 p.2)^2 ∂μ.prod μ):=by
  obtain ⟨ε,hε,hG⟩:=actual_london_two_electron_ionic_gap_minorant μ hDim b
  refine ⟨ε,hε,?_⟩
  intro ψ hψ T hT hL hR hI
  have H:=hG ψ hψ T hT hL hR
  have hF:MemLp (fun p:E×E=>ψ p.1 p.2) 2 (μ.prod μ):=(actual_london_smooth_compact_pair_form_domain μ hDim ψ hψ hT.le hL hR b).1
  have hVFI:Integrable (fun p:E×E=>londonHalfRepulsionMinorant p*(ψ p.1 p.2)^2) (μ.prod μ):=hF.integrable_sq.bdd_mul (london_half_repulsion_minorant_cont.aestronglyMeasurable) ⟨1,fun p=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (london_half_repulsion_minorant_bounds p).1.le];exact (london_half_repulsion_minorant_bounds p).2⟩
  have hP:∀ᵐp:E×E ∂μ.prod μ,londonHalfRepulsionMinorant p*(ψ p.1 p.2)^2≤(1/2:ℝ)*‖p.1-p.2‖⁻¹*(ψ p.1 p.2)^2:=by
    filter_upwards [london_pair_diagonal_null μ hDim] with p hp
    have hN:0<‖p.1-p.2‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold londonHalfRepulsionMinorant
    have H:=inv_anti₀ hN (show ‖p.1-p.2‖≤1+‖p.1-p.2‖ by linarith)
    rw [one_div,mul_inv]
    simpa only [one_div] using (mul_le_mul_of_nonneg_left H (show 0≤(2:ℝ)⁻¹ by norm_num))
  exact H.trans (add_le_add_left (integral_mono_ae hVFI hI hP) _)

#print axioms actual_london_two_electron_ionic_gap_minorant
#print axioms actual_london_two_electron_ionic_coulomb_gap
end
end LondonLower
