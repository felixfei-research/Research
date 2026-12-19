import AABPoissonOnlineCertificate
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
set_option maxHeartbeats 1000000

theorem poissonAuxValue_le_terminal_only {n K : ℕ} (hn : 2≤n) (hK : 1≤K)
    {h M A : ℝ} (hh : 0<h) (hM : 0<M) (hA : 0≤A) :
    genuinePoissonAuxValue K n h M A≤A := by
  classical
  let D : PoissonVirtualRule n := fun _ _ _ => false
  have hD : TapeMeasurablePoissonRule D := fun _ _ => measurable_const
  have hb := (genuinePoissonAuxCosts_valid hn K hK hh hM hA).2
  refine (csInf_le hb ⟨D,hD,rfl⟩).trans ?_
  haveI : IsProbabilityMeasure (poissonAuxLaw n h M) := poissonAuxLaw_probability hn hh hM
  have hI := genuinePoissonAuxCost_integrable_early hn hh hM hA K D hD
  change (∫ p,genuinePoissonAuxCost K h M A D p ∂poissonAuxLaw n h M)≤A
  have H := integral_mono hI (integrable_const A) (fun (p : PoissonRectangleSample (CheapPhysicalOffer n)) => ?_)
  · simpa [integral_const,measureReal_univ_eq_one,one_smul] using H
  let b := actualPoissonVirtualReplay K D (strictMarkedHistory Prod.fst p.2 h)
  have hb' : virtualComponentCount b ≤ n+1 := by
    unfold virtualComponentCount
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (le_of_eq (by simp))
  have hbn : (virtualComponentCount b:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hb'
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hpaid : poissonPaid K M D p = 0 := by
    simp [poissonPaid,poissonPriceScore,D]
  change poissonPaid K M D p + A*((virtualComponentCount b:ℝ)-1)/n≤A
  rw [hpaid,zero_add]
  apply (div_le_iff₀ hnR).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hbn hA]

theorem genuinePoissonUnrestrictedValue_unit_le_four {n : ℕ} (hn : 2≤n) :
    genuinePoissonUnrestrictedValue hn 1 ≤ 4 := by
  let η (k : ℕ) : ℝ := 1-1/((k:ℝ)+2)
  have hη (k : ℕ) : 0<η k := by
    unfold η
    have h : (0:ℝ)<(k:ℝ)+2 := by positivity
    have h1 : (1:ℝ)/((k:ℝ)+2)<1 := (div_lt_iff₀ h).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    linarith
  have hη1 (k : ℕ) : η k<1 := by
    unfold η
    exact sub_lt_self 1 (by positivity)
  let f (k : ℕ) : ℝ := 4/η k + (4/η k)/((k:ℝ)+1)
  have hf (k : ℕ) : genuinePoissonUnrestrictedValue hn 1 ≤ ENNReal.ofReal (f k) := by
    have H := genuine_poisson_upper_value_comparison (K:=k+1) (M:=1) hn (by omega) (hη k) (hη1 k) (by norm_num)
    have E := poissonAuxValue_le_terminal_only (K:=k+1) hn (by omega)
      (h:=1-η k) (M:=1) (A:=4/η k) (sub_pos.mpr (hη1 k)) (by norm_num) (div_nonneg (by norm_num) (hη k).le)
    refine H.trans ?_
    unfold f
    rw [ENNReal.ofReal_add (div_nonneg (by norm_num : (0:ℝ)≤4) (hη k).le)
      (div_nonneg (div_nonneg (by norm_num : (0:ℝ)≤4) (hη k).le) (by positivity))]
    exact add_le_add (ENNReal.ofReal_le_ofReal E) (by simp)
  have hηlim : Tendsto η atTop (𝓝 1) := by
    have ht : Tendsto (fun k : ℕ => (k:ℝ)+2) atTop atTop := tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop
    have H : Tendsto (fun k : ℕ => 1/((k:ℝ)+2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
    simpa [η] using tendsto_const_nhds.sub H
  have hA : Tendsto (fun k => 4/η k) atTop (𝓝 4) := by
    simpa using (tendsto_const_nhds (x:=(4:ℝ))).div hηlim one_ne_zero
  have ht : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop := tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop
  have hlim : Tendsto f atTop (𝓝 4) := by simpa [f] using hA.add (hA.div_atTop ht)
  have hR := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  have E := ge_of_tendsto (x:=(atTop : Filter ℕ)) hR (Eventually.of_forall hf)
  simpa using E

#print axioms genuinePoissonUnrestrictedValue_unit_le_four
end AABFluid
