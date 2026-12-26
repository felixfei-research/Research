import LondonActualHydrogenGroundDensity
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonGroundCutRaw (χ:ℝ→ℝ)(s:ℝ)(x:E):ℝ:=
  londonHydrogenOrbital μ x * χ (‖x‖/s)

def londonGroundCutMass (χ:ℝ→ℝ)(s:ℝ):ℝ:=∫x:E,(londonGroundCutRaw μ χ s x)^2 ∂μ

def londonGroundCutOrbital (χ:ℝ→ℝ)(s:ℝ)(x:E):ℝ:=
  londonGroundCutRaw μ χ s x / Real.sqrt (londonGroundCutMass μ χ s)

def londonGroundTail (s:ℝ):ℝ:=
  (2*(s/20)^2+2*(s/20)+1)*Real.exp (-2*(s/20))

include μ in
/-- Actual finite-radius hydrogen cutoff density constructed and normalized
by its own mass; the unnormalized deficit is bounded by the explicit
hydrogen tail. The fixed radial cutoff is a function, not an assumed
normalized probability density. Smooth cutoffs are allowed; continuity
suffices for this mass statement. -/
theorem actual_london_cutoff_normalized_ground_density (hDim:Module.finrank ℝ E=3)
    (χ:ℝ→ℝ)(hχ:Continuous χ)(hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    {s:ℝ}(hs:0<s):
    (0<londonGroundCutMass μ χ s ∧ londonGroundCutMass μ χ s≤1 ∧
     1-londonGroundCutMass μ χ s≤londonGroundTail s) ∧
    (Integrable (fun x:E=>(londonGroundCutOrbital μ χ s x)^2) μ ∧
     (∫x:E,(londonGroundCutOrbital μ χ s x)^2 ∂μ)=1) ∧
    (∀x y:E,‖x‖=‖y‖→londonGroundCutOrbital μ χ s x=londonGroundCutOrbital μ χ s y) ∧
    (∀x:E, s/10≤‖x‖→londonGroundCutOrbital μ χ s x=0):=by
  have hG:=actual_london_hydrogen_normalized_density μ hDim
  let g:=londonHydrogenOrbital μ
  let f:=londonGroundCutRaw μ χ s
  let β:=londonGroundCutMass μ χ s
  have hgC:Continuous g:=by unfold g londonHydrogenOrbital londonHydrogenRaw; fun_prop
  have hfC:Continuous f:=by unfold f londonGroundCutRaw; exact hgC.mul (hχ.comp (continuous_norm.div_const s))
  have hpoint:∀x:E,(f x)^2≤(g x)^2:=by
    intro x
    change (g x * χ (‖x‖/s))^2≤_
    rw [mul_pow]
    have H:(χ (‖x‖/s))^2≤1:=by nlinarith only [hχ0 (‖x‖/s),hχ1 (‖x‖/s),mul_nonneg (hχ0 (‖x‖/s)) (sub_nonneg.mpr (hχ1 (‖x‖/s)))]
    simpa using mul_le_mul_of_nonneg_left H (sq_nonneg (g x))
  have hI:Integrable (fun x:E=>f x^2) μ:=by
    apply hG.1.mono' (hfC.pow 2).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpoint x
  have hF0: f (0:E)≠0:=by
    change g 0 * χ (‖(0:E)‖/s)≠0
    rw [norm_zero,zero_div,hχin 0 (by norm_num),mul_one]
    exact (hG.2.2.1 0).ne'
  have hβp:0<β:=integral_pos_of_integrable_nonneg_nonzero (hfC.pow 2) hI (fun x=>sq_nonneg _) (pow_ne_zero _ hF0)
  have hβ1:β≤1:=by simpa [β,londonGroundCutMass,f,hG.2.1] using (integral_mono hI hG.1 hpoint)
  have hA:0≤s/20:=by positivity
  let tail: E→ℝ:=(closedBall (0:E) (s/20))ᶜ.indicator (fun x=>(g x)^2)
  have hTailI:Integrable tail μ:=(integrable_indicator_iff measurableSet_closedBall.compl).2 hG.1.integrableOn
  have hTailMass: (∫x,tail x ∂μ)=londonGroundTail s:=
    (actual_london_hydrogen_normalized_spatial_tail μ hDim hA).2
  have hDiff:∀x:E,g x^2-f x^2≤tail x:=by
    intro x
    by_cases hx:x∈closedBall (0:E) (s/20)
    · have hsmall:‖x‖/s≤(1/20:ℝ):=by
        apply (div_le_iff₀ hs).2
        have H:‖x‖≤s/20:=by simpa [mem_closedBall,dist_zero_right] using hx
        linarith
      change g x^2-(g x*χ (‖x‖/s))^2≤_
      rw [hχin _ hsmall,mul_one]
      unfold tail
      rw [indicator_of_notMem (show x∉(closedBall (0:E) (s/20))ᶜ from by simpa using hx)]
      ring_nf
      norm_num
    · unfold tail
      rw [indicator_of_mem (show x∈(closedBall (0:E) (s/20))ᶜ from hx)]
      linarith only [sq_nonneg (f x)]
  have hErr:1-β≤londonGroundTail s:=by
    have H:=integral_mono (hG.1.sub hI) hTailI hDiff
    change (∫x:E,londonHydrogenOrbital μ x^2-f x^2 ∂μ)≤∫x:E,tail x ∂μ at H
    rw [integral_sub hG.1 hI,hG.2.1,hTailMass] at H
    exact H
  have hNormEq:(fun x:E=>(londonGroundCutOrbital μ χ s x)^2)=fun x=>(f x)^2*β⁻¹:=by
    funext x
    change (f x /Real.sqrt β)^2=_
    rw [div_pow,Real.sq_sqrt hβp.le,div_eq_mul_inv]
  refine ⟨⟨hβp,hβ1,hErr⟩,⟨?_,?_⟩,?_,?_⟩
  · rw [hNormEq]; exact hI.mul_const _
  · rw [hNormEq,integral_mul_const]; change β*β⁻¹=1; exact mul_inv_cancel₀ hβp.ne'
  · intro x y hxy
    unfold londonGroundCutOrbital londonGroundCutRaw londonHydrogenOrbital londonHydrogenRaw
    rw [hxy]
  · intro x hx
    unfold londonGroundCutOrbital londonGroundCutRaw
    have H:1/10≤‖x‖/s:=by apply (le_div_iff₀ hs).2; linarith
    rw [hχout _ H,mul_zero,zero_div]

/-- A uniform tail error sufficient for the relative all-geometry
cutoff budget: s^6 times the actual mass tail tends to zero. -/
theorem actual_london_hydrogen_cutoff_tail_decay:
    Tendsto (fun s:ℝ=>s^6*londonGroundTail s) atTop (𝓝 0):=by
  have hAt:Tendsto (fun s:ℝ=>(1/10:ℝ)*s) atTop atTop:=
    (tendsto_const_mul_atTop_of_pos (by norm_num:0<(1/10:ℝ))).2 tendsto_id
  have H8: Tendsto (fun s:ℝ=>((1/10:ℝ)*s)^8*Real.exp (-((1/10:ℝ)*s))) atTop (𝓝 0):=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp hAt
  have H7: Tendsto (fun s:ℝ=>((1/10:ℝ)*s)^7*Real.exp (-((1/10:ℝ)*s))) atTop (𝓝 0):=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 7).comp hAt
  have H6: Tendsto (fun s:ℝ=>((1/10:ℝ)*s)^6*Real.exp (-((1/10:ℝ)*s))) atTop (𝓝 0):=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp hAt
  have HH:=((H8.const_mul (500000:ℝ)).add (H7.const_mul 1000000)).add (H6.const_mul 1000000)
  convert HH using 1
  · funext s
    unfold londonGroundTail
    rw [show (-2:ℝ)*(s/20)=-(1/10*s) by ring]
    ring
  · norm_num

variable {S:Type*} [Fintype S] [DecidableEq S]

include μ in
/-- Actual atom-count independent total ground-cutoff mass deficit,
normalized radial density at every site and disjoint physical supports
in the all-site geometry of the London law. -/
theorem actual_london_all_site_cutoff_ground_mass_budget
    (hDim:Module.finrank ℝ E=3)(χ:ℝ→ℝ)(hχ:Continuous χ)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    {ε:ℝ}(hε:0<ε):
    ∃R0:ℝ,0<R0 ∧ ∀y:S→E,
       (∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R0≤dist (y i) (y j))→
       let s:=londonNearestDist y
       (∀i:S,(∫x:E,(londonGroundCutOrbital μ χ (s i) x)^2 ∂μ)=1) ∧
       (∀i j:S,i≠j→Disjoint (Function.support (fun x:E=>londonGroundCutOrbital μ χ (s i) (x-y i)))
         (Function.support (fun x:E=>londonGroundCutOrbital μ χ (s j) (x-y j)))) ∧
       (∑i,(1-londonGroundCutMass μ χ (s i)))≤ε*londonWeight (fun i j=>dist (y i) (y j)):=by
  classical
  have H:=actual_london_hydrogen_cutoff_tail_decay.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))
  obtain ⟨L,hL⟩:=eventually_atTop.1 H
  let R0:=max 1 L
  have hR:0<R0:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨R0,hR,?_⟩
  intro y hOther hsep s
  have hNd:=actual_london_nearest_distance y hOther hR hsep
  have hs:∀i,0<s i:=fun i=>hR.trans_le (hNd i).1
  have hCut:∀i, (0<londonGroundCutMass μ χ (s i) ∧ londonGroundCutMass μ χ (s i)≤1 ∧
      1-londonGroundCutMass μ χ (s i)≤londonGroundTail (s i)) ∧
    (Integrable (fun x:E=>(londonGroundCutOrbital μ χ (s i) x)^2) μ ∧
      (∫x:E,(londonGroundCutOrbital μ χ (s i) x)^2 ∂μ)=1) ∧
    (∀x y:E,‖x‖=‖y‖→londonGroundCutOrbital μ χ (s i) x=londonGroundCutOrbital μ χ (s i) y) ∧
    (∀x:E,s i/10≤‖x‖→londonGroundCutOrbital μ χ (s i) x=0):=
      fun i=>actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout (hs i)
  refine ⟨fun i=>(hCut i).2.1.2,?_,?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi:‖x-y i‖<s i/10:=lt_of_not_ge (fun h=>(Function.mem_support.mp hxi) ((hCut i).2.2.2 _ h))
    have hj:‖x-y j‖<s j/10:=lt_of_not_ge (fun h=>(Function.mem_support.mp hxj) ((hCut j).2.2.2 _ h))
    have hTri:=dist_triangle (y i) x (y j)
    rw [dist_comm (y i) x,dist_eq_norm x (y i),dist_eq_norm x (y j)] at hTri
    have hI: s i≤dist (y i) (y j):=(hNd i).2.1 j hij.symm
    have hJ: s j≤dist (y i) (y j):=by simpa [dist_comm (y i) (y j)] using (hNd j).2.1 i hij
    linarith only [hi,hj,hTri,hI,hJ,hs i]
  · have hTail:∀i,londonGroundTail (s i)≤(ε/2)*(s i^6)⁻¹:=by
      intro i
      have H:=hL (s i) ((le_max_right _ _).trans (hNd i).1)
      change s i^6*londonGroundTail (s i)<ε/2 at H
      rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (hs i) 6)]
      linarith
    have H1:=actual_london_nearest_weight_le y s (fun i=>(hNd i).2.2)
    calc
      _≤∑i,londonGroundTail (s i):=Finset.sum_le_sum (fun i _=>(hCut i).1.2.2)
      _≤∑i,(ε/2)*(s i^6)⁻¹:=Finset.sum_le_sum (fun i _=>hTail i)
      _=(ε/2)*(∑i,(s i^6)⁻¹):=(Finset.mul_sum _ _ _).symm
      _≤(ε/2)*(2*londonWeight (fun i j=>dist (y i) (y j))):=mul_le_mul_of_nonneg_left H1 (by positivity)
      _=_:=by ring

#print axioms actual_london_cutoff_normalized_ground_density
#print axioms actual_london_hydrogen_cutoff_tail_decay
#print axioms actual_london_all_site_cutoff_ground_mass_budget
end
end LondonLower
