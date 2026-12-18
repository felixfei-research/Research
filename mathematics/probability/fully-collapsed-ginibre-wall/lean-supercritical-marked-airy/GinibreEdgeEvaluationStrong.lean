import GinibreEdgeEvaluation

open MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section

set_option maxHeartbeats 1600000

/-- Classical input: the **unmarked** Airy projection and the locally uniform limit of the
normalized GUE Hermite projection kernels in the stated edge coordinates. -/
structure EdgeHermiteInput (P : BulkEnd) (K : ℝ → ℝ → ℂ) : Prop where
  selfAdjoint : P.adjoint = P
  strongProjection : ∀ f, Tendsto (fun n => edgeProjector n f) atTop (𝓝 (P f))
  continuousKernel : Continuous fun p : ℝ × ℝ => K p.1 p.2
  localKernel : TendstoLocallyUniformly (fun n (p : ℝ × ℝ) => edgeProjectionKernel n p.1 p.2)
    (fun p => K p.1 p.2) atTop

private lemma edgeRawEval_eventually_local (P : BulkEnd) (K : ℝ → ℝ → ℂ)
    (H : EdgeHermiteInput P K) (v ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in (atTop : Filter ℕ), ∀ w ∈ Ioc v (v+δ),
      ‖edgeRawEval n v - edgeRawEval n w‖ < ε := by
  let R := Icc (v-1) (v+1)
  have hcompact : IsCompact (R ×ˢ R) := isCompact_Icc.prod isCompact_Icc
  have hUni : TendstoUniformlyOn (fun n (p : ℝ × ℝ) => edgeProjectionKernel n p.1 p.2)
      (fun p => K p.1 p.2) atTop (R ×ˢ R) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcompact).mp
      H.localKernel.tendstoLocallyUniformlyOn
  have hp : 0 < ε^2/16 := by positivity
  have hF := Metric.tendstoUniformlyOn_iff.mp hUni (ε^2/16) hp
  let g := fun z : ℝ × ℝ => (K z.1 z.2).re
  have hg : Continuous g := Complex.continuous_re.comp H.continuousKernel
  obtain ⟨r,hr,hnear⟩ := (Metric.continuousAt_iff.mp (hg.continuousAt (x := (v,v)))) (ε^2/16) hp
  let δ := min 1 (r/2)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ,hd,?_⟩
  filter_upwards [hF] with n hn w hw
  have hv : v ∈ R := by constructor <;> linarith
  have hwR : w ∈ R := by
    have h1 := hw.1
    have h2 := hw.2
    have hd1 : δ ≤ 1 := min_le_left _ _
    constructor <;> linarith
  have hwD : dist w v < r := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hw.1)]
    have hd2 : δ ≤ r/2 := min_le_right _ _
    linarith only [hw.2,hd2,hr]
  have hre (x y : ℂ) (h : dist x y < ε^2/16) :
      |x.re-y.re| < ε^2/16 := by
    rw [dist_eq_norm] at h
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm (x-y)).trans_lt h
  have hK (z : ℝ × ℝ) (hz : z ∈ R ×ˢ R) (hc : dist z (v,v) < r) :
      |(edgeProjectionKernel n z.1 z.2).re - (K v v).re| < ε^2/8 := by
    have h1 := hre _ _ ((dist_comm _ _).trans_lt (hn z hz))
    have h2 := hnear hc
    change dist (K z.1 z.2).re (K v v).re < ε^2/16 at h2
    rw [Real.dist_eq] at h2
    linarith [abs_sub_le ((edgeProjectionKernel n z.1 z.2).re) (K z.1 z.2).re (K v v).re]
  have hVV := hK (v,v) ⟨hv,hv⟩ (by simpa using hr)
  have hVW := hK (v,w) ⟨hv,hwR⟩ (by rw [Prod.dist_eq]; simpa using max_lt hr hwD)
  have hWW := hK (w,w) ⟨hwR,hwR⟩ (by rw [Prod.dist_eq]; simpa using hwD)
  have hs : ‖edgeRawEval n v-edgeRawEval n w‖^2 < ε^2 := by
    have hh : ‖edgeRawEval n v-edgeRawEval n w‖^2 =
        (edgeProjectionKernel n v v).re - 2*(edgeProjectionKernel n v w).re +
        (edgeProjectionKernel n w w).re := by
      rw [norm_sub_sq (𝕜 := ℂ),← edgeRawEval_inner,← edgeRawEval_inner,← edgeRawEval_inner]
      change _ = RCLike.re ⟪edgeRawEval n v,edgeRawEval n v⟫_ℂ -
        2*RCLike.re ⟪edgeRawEval n v,edgeRawEval n w⟫_ℂ +
        RCLike.re ⟪edgeRawEval n w,edgeRawEval n w⟫_ℂ
      simp only [inner_self_eq_norm_sq]
    rw [hh]
    have h1 := (abs_lt.mp hVV).2
    have h2 := (abs_lt.mp hVW).1
    have h3 := (abs_lt.mp hWW).2
    linarith [sq_nonneg ε]
  nlinarith [norm_nonneg (edgeRawEval n v-edgeRawEval n w)]

private lemma edgeRawEval_near_avg (n : ℕ) (v δ ε : ℝ) (hδ : 0 < δ)
    (h : ∀ x ∈ Ioc v (v+δ), ‖edgeRawEval n v-edgeRawEval n x‖ ≤ ε) :
    ‖edgeRawEval n v - edgeProjector n (bulkBoxMean v δ hδ)‖ ≤ ε := by
  let s := Ioc v (v+δ)
  have hmeasure : volume.real s = δ := by
    unfold s Measure.real
    rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal hδ.le]
  have hg : IntegrableOn (edgeRawEval n) s := by
    unfold s
    exact ((edgeRawEval_continuous n).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hgc : IntegrableOn (fun _ => edgeRawEval n v) s := by
    apply integrableOn_const <;> first | exact enorm_ne_top | simp [s,Real.volume_Ioc]
  rw [edgeProjection_box_mean]
  change ‖edgeRawEval n v - (δ⁻¹:ℝ) • ∫ x in s,edgeRawEval n x‖ ≤ _
  have heq : edgeRawEval n v - (δ⁻¹:ℝ) • (∫ x in s,edgeRawEval n x) =
      (δ⁻¹:ℝ) • ∫ x in s, (edgeRawEval n v - edgeRawEval n x) := by
    rw [integral_sub hgc hg, integral_const, measureReal_restrict_apply_univ, hmeasure,
      smul_sub,smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
  rw [heq,norm_smul,Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hδ.le)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hδ.le)).trans ?_
  have hi := (hgc.sub hg).norm
  have hj : IntegrableOn (fun _ => ε) s := by
    apply integrableOn_const <;> first | exact enorm_ne_top | simp [s,Real.volume_Ioc]
  have hh : ∀ᵐ x ∂volume.restrict s, ‖edgeRawEval n v-edgeRawEval n x‖ ≤ ε := by
    filter_upwards [ae_restrict_mem (s := s) measurableSet_Ioc] with x hx
    exact h x hx
  refine (mul_le_mul_of_nonneg_left (integral_mono_ae hi hj hh) (inv_nonneg.mpr hδ.le)).trans_eq ?_
  rw [integral_const,measureReal_restrict_apply_univ,hmeasure,smul_eq_mul,← mul_assoc, inv_mul_cancel₀ hδ.ne',one_mul]

theorem edgeRawEval_strong (P : BulkEnd) (K : ℝ → ℝ → ℂ) (H : EdgeHermiteInput P K) (v : ℝ) :
    ∃ E : BulkL2, Tendsto (fun n => edgeRawEval n v) atTop (𝓝 E) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨δ,hδ,hclose⟩ := edgeRawEval_eventually_local P K H v (ε/4) (by positivity)
  have hf := H.strongProjection (bulkBoxMean v δ hδ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hclose
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hf (ε/4) (by positivity)
  refine ⟨max N M,fun j hj k hk => ?_⟩
  have hjN : N ≤ j := le_trans (le_max_left _ _) hj
  have hkN : N ≤ k := le_trans (le_max_left _ _) hk
  have hjM : M ≤ j := le_trans (le_max_right _ _) hj
  have hkM : M ≤ k := le_trans (le_max_right _ _) hk
  let J := edgeProjector j (bulkBoxMean v δ hδ)
  let L := edgeProjector k (bulkBoxMean v δ hδ)
  let A := P (bulkBoxMean v δ hδ)
  have hjclose : dist (edgeRawEval j v) J ≤ ε/4 := by
    rw [dist_eq_norm]
    exact edgeRawEval_near_avg j v δ (ε/4) hδ (fun x hx => (hN _ hjN x hx).le)
  have hkclose : dist L (edgeRawEval k v) ≤ ε/4 := by
    rw [dist_comm L,dist_eq_norm]
    exact edgeRawEval_near_avg k v δ (ε/4) hδ (fun x hx => (hN _ hkN x hx).le)
  have hjA : dist J A < ε/4 := hM j hjM
  have hkA : dist A L < ε/4 := (dist_comm A L).trans_lt (hM k hkM)
  linarith [dist_triangle (edgeRawEval j v) J (edgeRawEval k v),
    dist_triangle J A (edgeRawEval k v),dist_triangle A L (edgeRawEval k v)]

#print axioms edgeRawEval_strong
end
end GinibreWall
