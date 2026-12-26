import LondonActualHydrogenKinetic
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Quantitative shifted atomic energy bound for an actual smooth
hydrogen cutoff orbital, relative to its genuine norm mass. -/
theorem actual_london_hydrogen_cutoff_energy_bound (hDim:Module.finrank ℝ E=3)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0)(hχ'in:∀t≤(1/20:ℝ),χ' t=0)
    {B:ℝ}(hB:0≤B)(hBd:∀t,|χ' t|≤B)
    {s:ℝ}(hs:0<s):
    let u:=londonGroundCutOrbital μ χ s
    0≤londonHydrogenShiftedForm μ u ∧
    londonHydrogenShiftedForm μ u≤(B/s)^2*londonGroundTail s/(2*londonGroundCutMass μ χ s):=by
  intro u
  obtain ⟨_,_,hDi,hE⟩:=actual_london_hydrogen_cutoff_kinetic_form μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hs
  have hβ:0<londonGroundCutMass μ χ s:=(actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout hs).1.1
  let g:=londonHydrogenOrbital μ
  let D:=fun x:E=>(g x)^2*(χ' (‖x‖/s)/s)^2
  let T: E→ℝ:=(closedBall (0:E) (s/20))ᶜ.indicator (fun x=>(g x)^2)
  have hTi:Integrable T μ:=(integrable_indicator_iff measurableSet_closedBall.compl).2 (actual_london_hydrogen_normalized_density μ hDim).1.integrableOn
  have hTail:(∫x:E,T x ∂μ)=londonGroundTail s:=(actual_london_hydrogen_normalized_spatial_tail μ hDim (show 0≤s/20 by positivity)).2
  have hDpt:∀x:E,D x≤(B/s)^2*T x:=by
    intro x
    by_cases hx:x∈closedBall (0:E) (s/20)
    · have H:‖x‖/s≤1/20:=by
        apply (div_le_iff₀ hs).2
        have hx':‖x‖≤s/20:=by simpa [mem_closedBall,dist_zero_right] using hx
        linarith
      simp [D,T,hχ'in _ H,hx]
    · have hp:|χ' (‖x‖/s)/s|≤B/s:=by
        rw [abs_div,abs_of_pos hs]
        exact div_le_div_of_nonneg_right (hBd _) hs.le
      have hsquare:(χ' (‖x‖/s)/s)^2≤(B/s)^2:=by
        rw [←sq_abs (χ' (‖x‖/s)/s)]
        exact pow_le_pow_left₀ (abs_nonneg _) hp _
      change (g x)^2*(χ' (‖x‖/s)/s)^2≤_
      rw [show T x=(g x)^2 from indicator_of_mem hx _]
      rw [mul_comm ((g x)^2)]
      exact mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)
  have hIntBound: (∫x:E,D x ∂μ)≤(B/s)^2*londonGroundTail s:=by
    calc
      _≤∫x:E,(B/s)^2*T x ∂μ:=integral_mono hDi (hTi.const_mul _) hDpt
      _=_:=by rw [integral_const_mul,hTail]
  rw [hE]
  refine ⟨div_nonneg (integral_nonneg (fun x=>mul_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity),?_⟩
  exact div_le_div_of_nonneg_right hIntBound (by positivity)

variable {S:Type*} [Fintype S] [DecidableEq S]

/-- Uniform all-site physical cutoff energy budget relative to the
actual pair W6. Atomic decay is not an assumed error parameter; it
follows from the true shifted form and actual exponential tail. -/
theorem actual_london_all_site_cutoff_energy_budget (hDim:Module.finrank ℝ E=3)
    (χ χ':ℝ→ℝ)(hχ:Continuous χ)(hχ':Continuous χ')(hD:∀t,HasDerivAt χ (χ' t) t)
    (hχ0:∀t,0≤χ t)(hχ1:∀t,χ t≤1)
    (hχin:∀t≤(1/20:ℝ),χ t=1)(hχout:∀t≥(1/10:ℝ),χ t=0)
    (hχ'out:∀t≥(1/10:ℝ),χ' t=0)(hχ'in:∀t≤(1/20:ℝ),χ' t=0)
    {B:ℝ}(hB:0≤B)(hBd:∀t,|χ' t|≤B)
    {ε:ℝ}(hε:0<ε):
    ∃R0:ℝ,0<R0 ∧ ∀y:S→E,
       (∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R0≤dist (y i) (y j))→
       let s:=londonNearestDist y
       (∀i:S,0≤londonHydrogenShiftedForm μ (londonGroundCutOrbital μ χ (s i))) ∧
       (∑i,londonHydrogenShiftedForm μ (londonGroundCutOrbital μ χ (s i)))≤ε*londonWeight (fun i j=>dist (y i) (y j)):=by
  classical
  let δ:=min (1/2:ℝ) (ε/(2*(B^2+1)))
  have hδ:0<δ:=lt_min (by norm_num) (by positivity)
  obtain ⟨L,hL⟩:=eventually_atTop.1 (actual_london_hydrogen_cutoff_tail_decay.eventually (gt_mem_nhds hδ))
  let R0:=max 1 L
  have hR:0<R0:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨R0,hR,?_⟩
  intro y hOther hsep s
  have hNd:=actual_london_nearest_distance y hOther hR hsep
  have hs:∀i,0<s i:=fun i=>hR.trans_le (hNd i).1
  have hs1:∀i,1≤s i:=fun i=>(le_max_left _ _).trans (hNd i).1
  have hBound:(∀i:S,londonGroundTail (s i)≤δ*(s i^6)⁻¹):=by
    intro i
    have H:=hL (s i) ((le_max_right _ _).trans (hNd i).1)
    change s i^6*londonGroundTail (s i)<δ at H
    rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (hs i) 6)]
    linarith
  have hBeta:(∀i:S,1/2≤londonGroundCutMass μ χ (s i)):=by
    intro i
    have hh:1-londonGroundCutMass μ χ (s i)≤londonGroundTail (s i):=(actual_london_cutoff_normalized_ground_density μ hDim χ hχ hχ0 hχ1 hχin hχout (hs i)).1.2.2
    have hInv:(s i^6)⁻¹≤1:=inv_le_one_of_one_le₀ (one_le_pow₀ (hs1 i))
    have hTail:londonGroundTail (s i)≤1/2:=by
      calc
        _≤δ*(s i^6)⁻¹:=hBound i
        _≤δ*1:=mul_le_mul_of_nonneg_left hInv hδ.le
        _=δ:=mul_one _
        _≤1/2:=min_le_left _ _
    linarith
  have hE:=fun i:S=>actual_london_hydrogen_cutoff_energy_bound μ hDim χ χ' hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hχ'in hB hBd (hs i)
  refine ⟨fun i=>(hE i).1,?_⟩
  have hSite:∀i:S,londonHydrogenShiftedForm μ (londonGroundCutOrbital μ χ (s i))≤(ε/2)*(s i^6)⁻¹:=by
    intro i
    have hTail0:0≤londonGroundTail (s i):=by unfold londonGroundTail; have H:=hs i; positivity
    have h1:(B/s i)^2≤B^2:=by
      apply pow_le_pow_left₀ (div_nonneg hB (hs i).le) _ _
      exact (div_le_iff₀ (hs i)).2 (by nlinarith [hB,hs1 i,mul_nonneg hB (sub_nonneg.mpr (hs1 i))])
    have h2:1≤2*londonGroundCutMass μ χ (s i):=by linarith [hBeta i]
    have h3:B^2*δ≤ε/2:=by
      have H:=mul_le_mul_of_nonneg_left (min_le_right (1/2:ℝ) (ε/(2*(B^2+1)))) (sq_nonneg B)
      change B^2*δ≤B^2*(ε/(2*(B^2+1))) at H
      apply H.trans
      rw [←mul_div_assoc,div_le_iff₀ (by positivity:0<2*(B^2+1))]
      nlinarith
    calc
      _≤(B/s i)^2*londonGroundTail (s i)/(2*londonGroundCutMass μ χ (s i)):=(hE i).2
      _≤(B/s i)^2*londonGroundTail (s i):=(div_le_iff₀ (by linarith:0<2*londonGroundCutMass μ χ (s i))).2 (by
        exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hTail0) h2)
      _≤B^2*londonGroundTail (s i):=mul_le_mul_of_nonneg_right h1 hTail0
      _≤B^2*(δ*(s i^6)⁻¹):=mul_le_mul_of_nonneg_left (hBound i) (sq_nonneg B)
      _=(B^2*δ)*(s i^6)⁻¹:=by ring
      _≤(ε/2)*(s i^6)⁻¹:=mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr (pow_nonneg (hs i).le _))
  have H:=actual_london_nearest_weight_le y s (fun i=>(hNd i).2.2)
  calc
    _≤∑i,(ε/2)*(s i^6)⁻¹:=Finset.sum_le_sum (fun i _=>hSite i)
    _=(ε/2)*(∑i,(s i^6)⁻¹):=(Finset.mul_sum _ _ _).symm
    _≤(ε/2)*(2*londonWeight (fun i j=>dist (y i) (y j))):=mul_le_mul_of_nonneg_left H (by positivity)
    _=_:=by ring

#print axioms actual_london_hydrogen_cutoff_energy_bound
#print axioms actual_london_all_site_cutoff_energy_budget
end
end LondonLower
