import LondonActualGlobalGroupedUpperClosedWitness
import LondonActualQuantitativeGroupedUpperUniform
import LondonActualGroupingUniform
import LondonActualC6UniformNearOptimizer
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 9000000
set_option linter.unusedSectionVars false
universe u
variable (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniform true physical fermionic upper half of the London law,
conditional on identifying the actual C6 closed energy form and
its complete compact odd/odd core. The separation threshold is
chosen before the finite site type, geometry, spin wave, grouping
and pair trials. No cross-energy or cutoff-energy assumption remains. -/
theorem actual_london_uniform_fermionic_upper_closed_witness
    (hDim:Module.finrank ℝ LondonSpace=3)(b:OrthonormalBasis I ℝ LondonSpace)
    (e:LondonSpace)(he:‖e‖=1)
    (J:H→L[ℝ] Lp ℝ 2 (μ.prod μ))(embed:LondonCompactOddPair LondonSpace→H)
    (hDense:DenseRange embed)(hForm:∀ψ,‖embed ψ‖^2=londonPairAtomicForm μ b ψ.wave)
    (hEmbed:∀ψ,J (embed ψ)=londonCorePairLp μ hDim b ψ)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0)(hχ'in:∀t≤(1/20:ℝ),χ' t=0)
    {B0:ℝ}(hB0:0≤B0)(hB0d:∀t,|χ' t|≤B0)
    {τ:ℝ}(hτ:0<τ):
    let C6:=londonC6FormCoefficient μ hDim e he J
    ∃R0:ℝ,0<R0 ∧ ∀(S:Type u) [Fintype S] [LinearOrder S],∀(y:S→LondonSpace)(R:ℝ),R0≤R→
    (∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R≤dist (y i) (y j))→
    ∀ζ:(S→Fin 2)→ℂ,(∑t:S→Fin 2,‖ζ t‖^2)=1→
    ∃P:(S→LondonSpace)→ℝ,
    (∑t:S→Fin 2,∫x:S→LondonSpace,‖londonFermionTrial y P ζ x t‖^2 ∂Measure.pi (fun _:S=>μ))=1 ∧
    (∃U:LondonPhysicalWeakSpinData (S:=S) μ b,U.wave=londonFermionTrial y P ζ ∧
       londonWeakFermionic μ U.wave ∧ londonWeakSpinfulEnergy μ b y U=londonFermionPhysicalForm μ b y P ζ) ∧
    londonFermionPhysicalForm μ b y P ζ+(Fintype.card S:ℝ)/2≤
      -(C6-τ)*londonWeight (fun i j=>dist (y i) (y j)):=by
  intro C6
  have hC:0≤C6:=by
    change 0≤londonC6FormCoefficient μ hDim e he J
    rw [(actual_london_c6_weak_inverse μ hDim e he J).2];positivity
  let η:=τ/(8*(C6+1))
  have hη:0<η:=by unfold η;positivity
  obtain ⟨N,hG⟩:=actual_london_realized_grouping_all μ hη
  obtain ⟨L,K,hL,hK,hPair⟩:=(actual_london_c6_uniform_compact_odd_trials μ hDim b e he J embed hDense hForm hEmbed).2 (τ/8) (by positivity)
  let M:ℝ:=(N:ℝ)^2
  have hM:0≤M:=sq_nonneg _
  let δ:=τ/(512*(L^2+1)*(K+1))
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨Rq,hRq,hUpper⟩:=actual_london_quantitative_grouped_upper_closed_witness μ hDim b χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hχ'in hB0 hB0d hδ (show 0<τ/8 by positivity)
  let A:=K*(L^2+6)
  let B:=6144*L^3*((K+1)/2)+8*M*K+C6*K*M+(6528:ℝ)*A^2*6291456
  have hB:0≤B:=by unfold B;positivity
  let R0:=max Rq (max 1 (max (20*L) (8*B/τ)))
  have hR0:0<R0:=hRq.trans_le (le_max_left _ _)
  refine ⟨R0,hR0,?_⟩
  intro S _ _ y R hR0R hOther hSep ζ hζ
  have hR:0<R:=hR0.trans_le hR0R
  have hR1:1≤R:=(le_max_left _ _).trans ((le_max_right _ _).trans hR0R)
  have hLs:L≤R/20:=by
    have HH:20*L≤R:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hR0R))
    linarith only [HH]
  have hB8:8*B/τ≤R:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hR0R))
  obtain ⟨g0,hCard,hRetain⟩:=hG S y hR hOther hSep
  let G:=LondonRealizedBins g0
  let g:=londonRealizedBin g0
  let D:=fun k:G=>LondonGroupSites g k
  have hSepDir:∀k:G,∀p:LondonOrderedPair (D k),‖y (londonPairSecond p).1-y (londonPairFirst p).1‖>0:=by
    intro k p
    have HH:=hSep (londonPairFirst p).1 (londonPairSecond p).1 (fun h=>london_pair_index_ne p (Subtype.ext h))
    rw [dist_eq_norm,norm_sub_rev] at HH
    exact hR.trans_le HH
  let dir:=fun (k:G)(p:LondonOrderedPair (D k))=>
    ‖y (londonPairSecond p).1-y (londonPairFirst p).1‖⁻¹ • (y (londonPairSecond p).1-y (londonPairFirst p).1)
  have hDir:∀k p,‖dir k p‖=1:=by
    intro k p;unfold dir
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (hSepDir k p).ne']
  choose ψ hRad hNorm hNear using fun k p=>hPair (dir k p) (hDir k p)
  have hSuppL:∀k (p:LondonOrderedPair (D k)) x z,L≤‖x‖→(ψ k p).wave x z=0:=by
    intro k p x z h;exact (ψ k p).suppL x z (by rw [hRad k p];exact h)
  have hSuppR:∀k (p:LondonOrderedPair (D k)) x z,L≤‖z‖→(ψ k p).wave x z=0:=by
    intro k p x z h;exact (ψ k p).suppR x z (by rw [hRad k p];exact h)
  have hCardR:∀k:G,(Fintype.card (LondonOrderedPair (D k)):ℝ)≤M:=fun k=>by unfold D M g; exact_mod_cast hCard k
  have hUpper0:=hUpper S G y g R ((le_max_left _ _).trans hR0R) hOther hSep
    (fun k p=>(ψ k p).wave) (fun k p=>(ψ k p).smooth) (fun k p=>(ψ k p).oddLeft) (fun k p=>(ψ k p).oddRight)
    L K M C6 (τ/8) hL hK hM hC (by positivity) hLs hSuppL hSuppR (fun k p=>(hNorm k p).le) hCardR hNear ζ hζ
  dsimp only at hUpper0
  obtain ⟨hNormF,hH1F,hEF⟩:=hUpper0
  refine ⟨_,hNormF,hH1F,?_⟩
  let W:=londonWeight (fun i j=>dist (y i) (y j))
  let Wk:=londonPartitionPairWeight g y
  let CErr:=6144*L^3*R⁻¹*((K+1)/2)+64*δ*L^2*((K+1)/2)+8*M*R⁻¹*K+C6*K*M*(R^6)⁻¹
  let Cross:ℝ:=(6528:ℝ)*A^2*6291456*(R^11)⁻¹
  have hW:0≤W:=actual_london_weight_nonnegative _
  have hWk:0≤Wk ∧ Wk≤W:=(actual_london_partition_pair_weight g y).2
  have hRetain0:(1-η)*W≤Wk:=hRetain
  have hR6:(R^6)⁻¹≤R⁻¹:=by
    apply inv_anti₀ hR
    simpa using pow_le_pow_right₀ hR1 (show 1≤(6:ℕ) by omega)
  have hR11:(R^11)⁻¹≤R⁻¹:=by
    apply inv_anti₀ hR
    simpa using pow_le_pow_right₀ hR1 (show 1≤(11:ℕ) by omega)
  have hδerr:64*δ*L^2*((K+1)/2)≤τ/8:=by
    unfold δ
    have HD:0<512*(L^2+1)*(K+1):=by positivity
    rw [show 64*(τ/(512*(L^2+1)*(K+1)))*L^2*((K+1)/2)= (32*τ*L^2*(K+1))/(512*(L^2+1)*(K+1)) by ring]
    apply (div_le_iff₀ HD).2
    nlinarith only [mul_nonneg hτ.le (show 0≤K+1 by positivity), mul_nonneg (mul_nonneg hτ.le (sq_nonneg L)) (show 0≤K+1 by positivity)]
  have hBX:B*R⁻¹≤τ/8:=by
    rw [←div_eq_mul_inv,div_le_iff₀ hR]
    have HB:8*B≤R*τ:=(div_le_iff₀ hτ).1 hB8
    linarith only [HB,mul_comm R τ]
  have hCErr:CErr+Cross≤τ/4:=by
    have H6:=mul_le_mul_of_nonneg_left hR6 (show 0≤C6*K*M by positivity)
    have H11:=mul_le_mul_of_nonneg_left hR11 (show 0≤(6528:ℝ)*A^2*6291456 by positivity)
    unfold CErr Cross B at *
    linarith only [H6,H11,hδerr,hBX]
  have hExtra:0≤τ/8+CErr:=by unfold CErr;positivity
  have hCrossP:0≤Cross:=by unfold Cross;positivity
  have hLost:C6*η≤τ/8:=by
    unfold η
    rw [←mul_div_assoc,div_le_iff₀ (show 0<8*(C6+1) by positivity)]
    nlinarith only [hτ.le]
  have Hret:=mul_le_mul_of_nonneg_left hRetain0 hC
  have Hloss:=mul_le_mul_of_nonneg_right hLost hW
  have Hpos:=mul_le_mul_of_nonneg_left hWk.2 hExtra
  have HErr:=mul_le_mul_of_nonneg_right hCErr hW
  change _≤-(C6-τ)*W
  change _≤(τ/8)*W-(C6-τ/8-CErr)*Wk+Cross*W at hEF
  nlinarith only [hEF,Hret,Hloss,Hpos,HErr,mul_nonneg hτ.le hW]

#print axioms actual_london_uniform_fermionic_upper_closed_witness
end
end LondonLower
