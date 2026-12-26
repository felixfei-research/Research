import LondonActualC6UniformBudget
import LondonActualLogCellBaseline
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Explicit separation of logarithmic radii, uniformly for arbitrarily
large individual nearest-neighbor distance. -/
lemma london_logcell_radius_small {s:ℝ}(hs:230400≤s):
    24*Real.log s≤s/10:=by
  have hs0:0<s:=by linarith
  have hSqrt:0<Real.sqrt s:=Real.sqrt_pos.2 hs0
  have H:=Real.log_le_sub_one_of_pos hSqrt
  have hLog:Real.log s=2*Real.log (Real.sqrt s):=by
    calc
      Real.log s=Real.log ((Real.sqrt s)^2):=by rw [Real.sq_sqrt hs0.le]
      _=2*Real.log (Real.sqrt s):=by rw [Real.log_pow];norm_num
  have hS:480≤Real.sqrt s:=by
    by_contra h
    have h2:(Real.sqrt s)^2<(480:ℝ)^2:=pow_lt_pow_left₀ (lt_of_not_ge h) (Real.sqrt_nonneg s) (by norm_num)
    rw [Real.sq_sqrt hs0.le] at h2
    norm_num at h2
    linarith only [h2,hs]
  have hM:=mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg s)
  nlinarith only [H,hLog,hM,Real.sq_sqrt hs0.le]

/-- The actual uniform logcell neutral C6 lower estimate: no scalar
budget, chosen blob, radius lower bound, or pairwise radius condition
is supplied. For every target coefficient error, a universal threshold
works simultaneously for arbitrarily many sites with arbitrarily
different separations, retaining a positive fraction of the shifted
free energy for later defect absorption. The actual local atomic
baseline has its uniform site-relative error at the same threshold. -/
theorem actual_london_uniform_logcell_neutral_C6_lower (hDim:Module.finrank ℝ E=3)
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(e₀:E)(he₀:‖e₀‖=1)
    {δ:ℝ}(hδ:0<δ):
    ∃θ:ℝ,0<θ ∧ θ<1 ∧ ∀C₀:ℝ,0≤C₀→∃R₀:ℝ,1<R₀ ∧
      ∀(S:Type v)[Fintype S][DecidableEq S],
      ∀(y:S→E)(s:S→ℝ),(∀i,R₀≤s i)→
      (∀i j,i≠j→s i≤dist (y i) (y j))→
      let ℓ:=fun i=>24*Real.log (s i)
      let d:=fun i=>C₀/(ℓ i)^2
      let C6:=londonActualCanonicalC6 μ hDim b e₀ he₀
      let W6:=londonWeight (fun i j=>dist (y i) (y j))
      ∀(W:S→E→ℝ),∀hW:∀i,Measurable (W i),
      ∀hB:∀i x,0≤W i x ∧ W i x≤d i,
      (∀i x,‖x‖≤(ℓ i)/2→W i x=0)→
      (∀i (T:E≃ₗᵢ[ℝ] E) x,W i (T x)=W i x)→
      let e:=fun i=>londonNeutralDirichletInf μ (W i) (ℓ i)
      (∀i,|e i|≤δ*(s i^6)⁻¹) ∧
      ∀G:LondonManyCovariantGraph μ S,G∈londonManyDirichlet μ ℓ →
      -‖G.1‖^2*W6*(C6+δ)≤
        (1-θ)*londonManyNeutralBilinear μ W hW d (fun i=>(hB i 0).1.trans (hB i 0).2) hB e G G+
        (1/2:ℝ)*(∑i:S,∑j:S,if i=j then 0 else
          ∫x:S→E,londonNeutralPairPotential (y j-y i) (x i) (x j)*(G.1 x)^2 ∂londonManyMeasure μ S):=by
  let C6:=londonActualCanonicalC6 μ hDim b e₀ he₀
  have hC6:0≤C6:=(actual_london_canonical_c6_weak_inverse μ hDim b e₀ he₀).1.le
  obtain ⟨ε,α,θ,hε,hα,hθ,hθ1,hBudget⟩:=actual_london_C6_uniform_budget hC6 hδ
  obtain ⟨g,hg,hFull⟩:=actual_london_real_space_C6_full_neutral_graph μ hDim hVolume b e₀ he₀ ε hε
  obtain ⟨ζ,hζ,hζI,hζ2,hζM,hζP,hζS,hζRad⟩:=actual_london_radial_c2_bump μ
  let C:=256*Real.pi*(∫x,(ζ x)^2 ∂μ)
  have hC:0≤C:=mul_nonneg (by positivity) (integral_nonneg (fun x=>sq_nonneg (ζ x)))
  obtain ⟨Rb,hRb,hBgt⟩:=hBudget g hg C 24 hC (by norm_num)
  refine ⟨θ,hθ,hθ1,?_⟩
  intro C₀ hC₀
  obtain ⟨L₀,hL₀,hLower⟩:=hFull C₀ hC₀
  obtain ⟨Rbase,hRbase,hBase⟩:=actual_london_logcell_baseline μ hDim b C₀ hC₀ δ hδ
  let R₀:=max Rb (max Rbase (max (Real.exp (L₀/24)) (230400:ℝ)))
  have hR₀:1<R₀:=hRb.trans_le (le_max_left _ _)
  refine ⟨R₀,hR₀,?_⟩
  intro S _ _ y s hs hSep ℓ d C6' W6 W hW hB hSupp hRot e
  have hBaseEach(i:S):|e i|≤δ*(s i^6)⁻¹:=
    hBase (s i) ((le_max_left _ _).trans ((le_max_right _ _).trans (hs i))) (W i) (hW i) (hB i) (hSupp i)
  refine ⟨hBaseEach,?_⟩
  intro G hG
  have hR:1≤R₀:=hR₀.le
  have hEll(i:S):L₀≤24*Real.log (s i):=by
    have H:Real.exp (L₀/24)≤s i:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hs i)))
    have H':=Real.log_le_log (Real.exp_pos _) H
    rw [Real.log_exp] at H'
    linarith only [H']
  have hSmall(i j:S)(hij:i≠j):24*Real.log (s i)≤dist (y i) (y j)/10:=by
    have hSi:230400≤s i:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hs i)))
    exact (london_logcell_radius_small hSi).trans (div_le_div_of_nonneg_right (hSep i j hij) (by norm_num))
  obtain ⟨hBud,hCoeff⟩:=hBgt R₀ (le_max_left _ _)
  have H:=hLower S y s ζ (show 0≤(24:ℝ) by norm_num) hR hs hα hSep hEll hSmall
    hζ hζM hζP hζS hζRad W hW hB hSupp hRot hBud G hG
  have hW6:0≤W6:=actual_london_weight_nonnegative _
  have hK:0≤‖G.1‖^2*W6:=mul_nonneg (sq_nonneg _) hW6
  exact (mul_le_mul_of_nonpos_left hCoeff (show -‖G.1‖^2*W6≤0 by nlinarith only [hK])).trans H

#print axioms actual_london_uniform_logcell_neutral_C6_lower
end
end LondonLower
