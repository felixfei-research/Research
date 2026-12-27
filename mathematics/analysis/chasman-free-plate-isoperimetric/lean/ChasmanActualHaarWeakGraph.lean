import ChasmanActualHaarFamilies

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Matrix
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1800000

lemma plate_weak_partial_probability_average {Y:Type*}[MeasurableSpace Y]
    (ν:Measure Y)[IsProbabilityMeasure ν]{d:ℕ}
    (A B:Y→(Fin d→ℝ)→ℝ)
    (hA:MemLp (fun z:Y×(Fin d→ℝ)=>A z.1 z.2) 2 (ν.prod (volume.restrict (actualOriginBall d))))
    (hB:MemLp (fun z:Y×(Fin d→ℝ)=>B z.1 z.2) 2 (ν.prod (volume.restrict (actualOriginBall d))))
    (j:Fin d)(hW:∀r,PlateWeakPartialOn (actualOriginBall d) j (A r) (B r)):
    PlateWeakPartialOn (actualOriginBall d) j (plateProbabilityAverage ν A) (plateProbabilityAverage ν B):=by
  intro φ hφ hS hSub
  let μ:=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  have hφL:MemLp φ 2 μ:=by
    change MemLp φ 2 (volume.restrict (actualOriginBall d))
    rw [actual_originBall_eq_radiusBall];exact plate_memLp_continuous_radiusBall hφ.continuous
  have hφD:MemLp (platePartial φ j) 2 μ:=by
    change MemLp (platePartial φ j) 2 (volume.restrict (actualOriginBall d))
    rw [actual_originBall_eq_radiusBall];exact plate_memLp_continuous_radiusBall
      ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  change (∫x,plateProbabilityAverage ν A x*platePartial φ j x ∂μ)=
    -(∫x,plateProbabilityAverage ν B x*φ x ∂μ)
  rw [plate_probability_average_pair ν μ A hA _ hφD,
    plate_probability_average_pair ν μ B hB _ hφL,←integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall (fun r=>hW r φ hφ hS hSub)

def plateHaarAvgF {d:ℕ}(w:PlateOG d→ℝ)(F:(Fin d→ℝ)→ℝ): (Fin d→ℝ)→ℝ:=
  plateProbabilityAverage (plateOGHaar d) (plateHaarRotF w F)
def plateHaarAvgG {d:ℕ}(w:PlateOG d→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)(j:Fin d): (Fin d→ℝ)→ℝ:=
  plateProbabilityAverage (plateOGHaar d) (plateHaarRotG w G j)
def plateHaarAvgH {d:ℕ}(w:PlateOG d→ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ)(j l:Fin d): (Fin d→ℝ)→ℝ:=
  plateProbabilityAverage (plateOGHaar d) (plateHaarRotH w H j l)

/-- The genuine mean-zero weak H² graph is preserved by bounded
measurable weighted averaging over the entire orthogonal group. Every
jet is the corresponding actual Haar integral of the rotated jet. -/
theorem plate_haar_average_weakH2 {d:ℕ}(w:PlateOG d→ℝ)(hw:Measurable w)
    {C:ℝ}(hC:0≤C)(hwb:∀R,|w R|≤C)
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (T:PlateWeakH2 (actualOriginBall d) F G H)
    (hF:Measurable F)(hG:∀j,Measurable (G j))(hH:∀j k,Measurable (H j k)):
    PlateWeakH2 (actualOriginBall d) (plateHaarAvgF w F) (plateHaarAvgG w G) (plateHaarAvgH w H):=by
  let ν:=plateOGHaar d
  let μ:=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  obtain ⟨hFL,hGL,hHL⟩:=plate_weighted_ortho_families_memLp w hw hC hwb T hF hG hH
  refine ⟨plate_probability_average_memLp ν μ _ hFL,fun j=>plate_probability_average_memLp ν μ _ (hGL j),
    fun j k=>plate_probability_average_memLp ν μ _ (hHL j k),?_,?_⟩
  · intro j
    apply plate_weak_partial_probability_average ν _ _ hFL (hGL j) j
    intro R
    exact plate_weak_partial_const_mul ((plate_ortho_weakH2 R⁻¹ T).2.2.2.1 j) (w R)
  · intro j k
    apply plate_weak_partial_probability_average ν _ _ (hGL j) (hHL j k) k
    intro R
    exact plate_weak_partial_const_mul ((plate_ortho_weakH2 R⁻¹ T).2.2.2.2 j k) (w R)

theorem plate_haar_average_mean_zero {d:ℕ}(w:PlateOG d→ℝ)(hw:Measurable w)
    {C:ℝ}(hC:0≤C)(hwb:∀R,|w R|≤C)
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (T:PlateWeakH2 (actualOriginBall d) F G H)
    (hF:Measurable F)(hG:∀j,Measurable (G j))(hH:∀j k,Measurable (H j k))
    (hMean:(∫x in actualOriginBall d,F x)=0):
    (∫x in actualOriginBall d,plateHaarAvgF w F x)=0:=by
  let ν:=plateOGHaar d
  let μ:=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  have hL:MemLp (fun z:PlateOG d×(Fin d→ℝ)=>plateHaarRotF w F z.1 z.2) 2 (ν.prod μ):=
    (plate_weighted_ortho_families_memLp w hw hC hwb T hF hG hH).1
  have HH:=plate_probability_average_pair ν μ _ hL (fun _=>1) (memLp_const (1:ℝ))
  simp only [mul_one] at HH
  change (∫x,plateProbabilityAverage ν (plateHaarRotF w F) x ∂μ)=0
  rw [HH]
  have E(R:PlateOG d):(∫x,plateHaarRotF w F R x ∂μ)=0:=by
    unfold plateHaarRotF plateRotFun
    rw [integral_const_mul,(plate_ortho_map_ball R⁻¹).integral_comp (plateOrthoEquiv R⁻¹).toHomeomorph.toMeasurableEquiv.measurableEmbedding F,hMean,mul_zero]
  simp_rw [E,integral_zero]

def plateTraceWeight (d:ℕ)(R:PlateOG d):ℝ:=
  (d:ℝ)*(∑j,(R:Matrix (Fin d) (Fin d) ℝ) j j)

lemma plateTraceWeight_meas (d:ℕ):Measurable (plateTraceWeight d):=by
  unfold plateTraceWeight
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro j hj
  have h0:Continuous (fun R:PlateOG d=>(R:Matrix (Fin d) (Fin d) ℝ)):=continuous_subtype_val
  have h1:Continuous (fun R:PlateOG d=>(R:Matrix (Fin d) (Fin d) ℝ) j):=(continuous_apply j).comp h0
  exact ((continuous_apply j).comp h1).measurable

lemma plateTraceWeight_bound (d:ℕ)(R:PlateOG d):|plateTraceWeight d R|≤(d:ℝ)^2:=by
  unfold plateTraceWeight
  rw [abs_mul,abs_of_nonneg (show 0≤(d:ℝ) by positivity),pow_two]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _≤∑j,|(R:Matrix (Fin d) (Fin d) ℝ) j j|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑_j:Fin d,(1:ℝ):=Finset.sum_le_sum (fun j _=>plate_ortho_entry_abs_le R j j)
    _=_:=by simp

#print axioms plate_haar_average_weakH2
#print axioms plate_haar_average_mean_zero
#print axioms plateTraceWeight_bound
end
end ChasmanFreePlate
