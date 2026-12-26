import LondonActualManyProductMollifier
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 20000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]

def londonManyBox (ℓ:S→ℝ):Set (S→E):=univ.pi (fun i=>closedBall (0:E) (ℓ i))
lemma london_many_box_compact (ℓ:S→ℝ):IsCompact (londonManyBox ℓ (E:=E)):=
  isCompact_univ_pi (fun _=>isCompact_closedBall _ _)

lemma london_many_core_tsupp (ℓ:S→ℝ)(f:londonManyCore ℓ (E:=E)):
    tsupport (f:((S→E)→ℝ))⊆londonManyBox ℓ:=by
  obtain ⟨r,hr,hR⟩:=f.2.2
  apply closure_minimal _ (london_many_box_compact ℓ (E:=E)).isClosed
  intro x hx
  rw [londonManyBox,mem_univ_pi]
  intro i
  rw [mem_closedBall,dist_zero_right]
  by_contra h
  exact hx (hR x i ((hr i).le.trans (le_of_not_ge h)))

lemma london_many_core_zero_outside (ℓ:S→ℝ)(f:londonManyCore ℓ (E:=E))(x:S→E)(hx:x∉londonManyBox ℓ):
    (f:((S→E)→ℝ)) x=0 ∧ fderiv ℝ (f:((S→E)→ℝ)) x=0:=by
  constructor
  · by_contra h
    exact hx (london_many_core_tsupp ℓ f (subset_tsupport _ h))
  · by_contra h
    exact hx (london_many_core_tsupp ℓ f ((support_fderiv_subset ℝ) h))

lemma london_many_box_indicator_mem (ℓ:S→ℝ):
    MemLp ((londonManyBox ℓ (E:=E)).indicator (fun _:S→E=>(1:ℝ))) 2 (londonManyMeasure μ S):=
  memLp_indicator_const _ (london_many_box_compact ℓ (E:=E)).measurableSet 1
    (Or.inr ((london_many_box_compact ℓ (E:=E)).measure_lt_top (μ:=londonManyMeasure μ S)).ne)

def londonManyBoxMass (ℓ:S→ℝ):ℝ:=
  ‖(london_many_box_indicator_mem μ ℓ).toLp _‖

lemma london_many_L2_indicator_bound {V:Type*}[NormedAddCommGroup V]
    (ℓ:S→ℝ)(f:(S→E)→V)(hF:MemLp f 2 (londonManyMeasure μ S)){c:ℝ}(hc:0≤c)
    (hB:∀x,‖f x‖≤c*((londonManyBox ℓ (E:=E)).indicator (fun _:S→E=>(1:ℝ))) x):
    ‖hF.toLp f‖≤c*londonManyBoxMass μ ℓ:=by
  let v:=((londonManyBox ℓ (E:=E)).indicator (fun _:S→E=>(1:ℝ)))
  let hV:=london_many_box_indicator_mem μ ℓ
  have h1:‖hF.toLp f‖≤‖(hV.const_smul c).toLp (c•v)‖:=by
    rw [Lp.norm_toLp,Lp.norm_toLp]
    apply ENNReal.toReal_mono ((hV.const_smul c).2.ne)
    apply eLpNorm_mono_ae
    filter_upwards [] with x
    rw [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hc (indicator_nonneg (fun _ _=>zero_le_one) x))]
    exact hB x
  rw [MemLp.toLp_const_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc] at h1
  exact h1

lemma london_many_partial_norm_le_fderiv (f:(S→E)→ℝ)(i:S)(x:S→E):
    ‖londonManyPartialGrad f i x‖≤‖fderiv ℝ f x‖:=by
  unfold londonManyPartialGrad
  rw [LinearIsometryEquiv.norm_map]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_single_le_one ℝ (fun _:S=>E) i)

/-- The authentic product Dirichlet graph topology is controlled by
uniform C¹ jets on one physical product box. No norm bound outside
the box is needed: the literal function and derivatives vanish there. -/
theorem actual_london_many_core_graph_jet_bound (ℓ:S→ℝ)(f:londonManyCore ℓ (E:=E)){c:ℝ}(hc:0≤c)
    (hC:∀x∈londonManyBox ℓ,‖(f:((S→E)→ℝ)) x‖≤c ∧ ‖fderiv ℝ (f:((S→E)→ℝ)) x‖≤c):
    ‖londonManyCoreGraph μ ℓ f‖≤2*c*londonManyBoxMass μ ℓ:=by
  let F:=londonManyCoreGraph μ ℓ f
  let z:=londonManyBoxMass μ ℓ
  have hz:0≤z:=norm_nonneg _
  have hM:‖F.1‖≤c*z:=by
    apply london_many_L2_indicator_bound μ ℓ (f:((S→E)→ℝ)) ((london_many_core_contDiff ℓ f).continuous.memLp_of_hasCompactSupport (london_many_core_compact ℓ f)) hc
    intro x
    by_cases hx:x∈londonManyBox ℓ
    · simpa [hx,indicator_of_mem] using (hC x hx).1
    · simp [hx,indicator_of_notMem,(london_many_core_zero_outside ℓ f x hx).1]
  have hV(i:S):‖F.2 i‖≤2*c*z:=by
    apply london_many_L2_indicator_bound μ ℓ (londonManyLiteralCov f i) (london_many_literal_cov_memLp μ _ (london_many_core_contDiff ℓ f) (london_many_core_compact ℓ f) i) (by positivity)
    intro x
    by_cases hx:x∈londonManyBox ℓ
    · rw [indicator_of_mem hx]
      have h1:‖londonManyPartialGrad f i x‖≤c:=(london_many_partial_norm_le_fderiv _ _ _).trans (hC x hx).2
      have h2:‖(f:((S→E)→ℝ)) x•londonManyRadial i x‖≤c:=by
        rw [norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (london_ground_radial_norm_le (x i))).trans (hC x hx).1
      change ‖londonManyLiteralCov f i x‖≤_
      unfold londonManyLiteralCov
      linarith only [norm_add_le (londonManyPartialGrad f i x) ((f:((S→E)→ℝ)) x•londonManyRadial i x),h1,h2]
    · rw [indicator_of_notMem hx]
      have H:=london_many_core_zero_outside ℓ f x hx
      change ‖londonManyLiteralCov f i x‖≤_
      unfold londonManyLiteralCov londonManyPartialGrad
      rw [H.1,H.2]
      simp
  have hM':‖F.1‖≤2*c*z:=hM.trans (by nlinarith only [hc,hz])
  have hV':‖F.2‖≤2*c*z:=(pi_norm_le_iff_of_nonneg (by positivity)).2 hV
  exact max_le hM' hV'

#print axioms actual_london_many_core_graph_jet_bound
end
end LondonLower
