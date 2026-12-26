import LondonActualAtomicCutoffGraph
import LondonActualNeutralDirichletMinimum
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonAtomicTail (r:ℝ):ℝ:=(2*r^2+2*r+1)*Real.exp (-2*r)

lemma london_ground_exterior_cutoff_gradient_zero {R:ℝ}(hR:0<R)(x:E)(hx:‖x‖<R):
    londonAtomicGradient (londonExteriorCutoff R) x=0:=by
  obtain ⟨hCd,_,hIn,_,_⟩:=actual_london_exterior_cutoff (E:=E) hR
  have HE:(londonExteriorCutoff R:E→ℝ)=ᶠ[𝓝 x] (fun _=>0):=by
    filter_upwards [((isOpen_lt continuous_norm continuous_const).mem_nhds hx)] with y hy
    exact hIn y (le_of_lt hy)
  have H:HasFDerivAt (londonExteriorCutoff R:E→ℝ) (0:E→L[ℝ]ℝ) x:=(hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq HE
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_zero]
  exact ((london_atomic_gradient_actual (londonExteriorCutoff R) hCd).2 x).unique H

lemma london_atomic_cov_l2_norm_coe (u:LondonAtomicH1Graph μ):
    ‖londonAtomicCovCLM μ u‖^2=∫x:E,‖(londonAtomicCovCLM μ u) x‖^2 ∂μ:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-- A genuine normalized hydrogen cusp cut off to the actual Dirichlet ball
has exponentially small shifted kinetic-Coulomb form (no short-distance
regularization error). The estimates hold uniformly for every R>0. -/
theorem actual_london_dirichlet_exponential_trial (hDim:Module.finrank ℝ E=3)
    {R ℓ:ℝ}(hR:0<R)(hL:2*R<ℓ)(hTail:londonAtomicTail (R/2)<1):
    ∃u:LondonAtomicH1Graph μ,u∈londonAtomicDirichlet μ ℓ ∧ ‖u.1‖=1 ∧
      londonAtomicGraphEnergy μ u≤(32/R^2)*londonAtomicTail (R/2)/(1-londonAtomicTail (R/2)):=by
  obtain ⟨hCd,hRange,hIn,hOut,hGrad⟩:=actual_london_exterior_cutoff (E:=E) hR
  let χ:E→ℝ:=fun x=>1-londonExteriorCutoff R x
  have hχ:ContDiff ℝ 1 χ:=contDiff_const.sub hCd
  have hB:∀x:E,|χ x|≤1:=by
    intro x
    have h0:0≤χ x:=sub_nonneg.mpr (hRange x).2
    rw [abs_of_nonneg h0]
    change 1-londonExteriorCutoff R x≤1
    linarith only [(hRange x).1]
  have hD:∀x:E,‖londonAtomicGradient χ x‖≤8/R:=by
    intro x
    rw [show χ=fun y:E=>1-londonExteriorCutoff R y by rfl,london_one_sub_gradient _ hCd,norm_neg]
    exact hGrad x
  let g:=londonAtomicNormalizedGroundGraph μ hDim
  let p:=londonAtomicCutoffCLM μ χ hχ zero_le_one (by positivity:0≤8/R) hB hD g
  have hP:p∈londonAtomicDirichlet μ ℓ:=actual_london_atomic_cutoff_to_dirichlet μ χ hχ zero_le_one (by positivity) hB hD (2*R) ℓ hL
    (fun x hx=>by simp [χ,hOut x hx]) g (actual_london_normalized_atomic_ground_graph μ hDim).1
  have H:=london_atomic_cutoff_graph_ae μ χ hχ zero_le_one (by positivity:0≤8/R) hB hD g
  have D:=actual_london_atomic_cutoff_cov μ χ hχ zero_le_one (by positivity:0≤8/R) hB hD g
  have hDg:londonAtomicCovCLM μ g=0:=by
    apply norm_eq_zero.mp
    have HH:‖londonAtomicCovCLM μ g‖^2/2=0:=(actual_london_normalized_atomic_ground_graph μ hDim).2.2
    nlinarith only [HH,norm_nonneg (londonAtomicCovCLM μ g)]
  have hG:∀ᵐx:E ∂μ,g.1 x=londonHydrogenOrbital μ x:=(londonAtomicGroundMemLp μ hDim).coeFn_toLp
  let B:=closedBall (0:E) (R/2)
  let T:=Bᶜ.indicator (fun x:E=>(londonHydrogenOrbital μ x)^2)
  have hGh:Integrable (fun x:E=>(londonHydrogenOrbital μ x)^2) μ:=(actual_london_hydrogen_normalized_density μ hDim).1
  have hTi:Integrable T μ:=hGh.indicator measurableSet_closedBall.compl
  have hT:(∫x:E,T x ∂μ)=londonAtomicTail (R/2):=(actual_london_hydrogen_normalized_spatial_tail μ hDim (show 0≤R/2 by positivity)).2
  have hMassPoint:∀ᵐ x:E ∂μ,(londonHydrogenOrbital μ x)^2-T x≤(p.1 x)^2:=by
    filter_upwards [H.1,hG] with x h1 h2
    change p.1 x=χ x*g.1 x at h1
    rw [h1,h2]
    by_cases hb:x∈B
    · have hrx:‖x‖≤R/2:=by simpa [B,mem_closedBall,dist_zero_right] using hb
      have hrxR:‖x‖≤R:=by linarith only [hrx,hR]
      rw [show T x=0 from indicator_of_notMem (by simpa using hb) _,show χ x=1 by simp [χ,hIn x hrxR],one_mul,sub_zero]
    · rw [show T x=(londonHydrogenOrbital μ x)^2 from indicator_of_mem (show x∈Bᶜ from hb) _]
      simp only [_root_.sub_self]
      positivity
  have hMass:=integral_mono_ae (hGh.sub hTi) (Lp.memLp p.1).integrable_sq hMassPoint
  change (∫x:E,(londonHydrogenOrbital μ x)^2-T x ∂μ)≤_ at hMass
  rw [integral_sub hGh hTi,hT,(actual_london_hydrogen_normalized_density μ hDim).2.1,london_atomic_norm_coe_sq μ p.1] at hMass
  have hCov:∀ᵐx:E ∂μ,‖(londonAtomicCovCLM μ p) x‖^2≤(64/R^2)*T x:=by
    rw [hDg] at D
    filter_upwards [D,hG,Lp.coeFn_zero (E:=E) (p:=2) (μ:=μ)] with x hx h2 h0
    change (londonAtomicCovCLM μ p) x=χ x•(0:Lp E 2 μ) x+g.1 x•londonAtomicGradient χ x at hx
    rw [h0,Pi.zero_apply,smul_zero,zero_add,h2] at hx
    rw [hx]
    by_cases hb:x∈B
    · have hrx:‖x‖≤R/2:=by simpa [B,mem_closedBall,dist_zero_right] using hb
      have hxR:‖x‖<R:=by linarith only [hrx,hR]
      have HG:londonAtomicGradient χ x=0:=by
        rw [show χ=fun y:E=>1-londonExteriorCutoff R y by rfl,london_one_sub_gradient _ hCd,london_ground_exterior_cutoff_gradient_zero hR x hxR,neg_zero]
      simp [HG,T,show x∉Bᶜ by simpa using hb]
    · rw [show T x=(londonHydrogenOrbital μ x)^2 from indicator_of_mem (show x∈Bᶜ from hb) _,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      have H:=pow_le_pow_left₀ (norm_nonneg _) (hD x) 2
      have HE:(8/R)^2=64/R^2:=by ring
      rw [HE] at H
      exact (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hGradEnergy:=integral_mono_ae (Lp.memLp (londonAtomicCovCLM μ p)).norm.integrable_sq (hTi.const_mul (64/R^2)) hCov
  rw [←london_atomic_cov_l2_norm_coe μ p,integral_const_mul,hT] at hGradEnergy
  have hMp:0<‖p.1‖:=by nlinarith only [hMass,hTail,norm_nonneg p.1]
  let u:=‖p.1‖⁻¹•p
  have huM:‖u.1‖=1:=by
    change ‖‖p.1‖⁻¹•p.1‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hMp.le),inv_mul_cancel₀ hMp.ne']
  refine ⟨u,(londonAtomicDirichlet μ ℓ).smul_mem _ hP,huM,?_⟩
  have hQ:londonAtomicGraphEnergy μ u=londonAtomicGraphEnergy μ p/‖p.1‖^2:=by
    unfold u londonAtomicGraphEnergy
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hMp.le)]
    ring
  have Hq:londonAtomicGraphEnergy μ p≤(32/R^2)*londonAtomicTail (R/2):=by
    unfold londonAtomicGraphEnergy
    calc
      _≤((64/R^2)*londonAtomicTail (R/2))/2:=div_le_div_of_nonneg_right hGradEnergy (by norm_num)
      _=_:=by ring
  have hT0:0≤londonAtomicTail (R/2):=by unfold londonAtomicTail;positivity
  rw [hQ]
  exact (div_le_div_of_nonneg_right Hq (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (mul_nonneg (by positivity) hT0) (by linarith) hMass)

#print axioms actual_london_dirichlet_exponential_trial
end
end LondonLower
