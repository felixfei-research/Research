import RobinThinSliceVolumeBound
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin
set_option maxHeartbeats 900000
theorem thin_slice_region_mono (k : ℕ) {D ε x : ℝ} (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2)
    {s t : ℝ} (hst : s≤t) :
    (thinSliceRegion k D ε x hD hε hx s).carrier⊆(thinSliceRegion k D ε x hD hε hx t).carrier := by
  rw [thin_slice_wall k hD hε hx s,thin_slice_wall k hD hε hx t]
  intro z hz j
  change crossWallL k j z<crossWallB k ε (thinSliceA D ε x) j+max t 0*‖crossWallL k j‖
  exact (hz j).trans_le (add_le_add_left (mul_le_mul_of_nonneg_right (max_le_max_right 0 hst) (norm_nonneg _)) _)
theorem thin_slice_readout_inside (k : ℕ) {D ε x : ℝ} (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2)
    (t : ℝ) (F : Point (k+3)→ℝ) :
    thinProjectedSliceReadout k D ε t F x=∫ y in (thinSliceRegion k D ε x hD hε hx t).carrier,F (axialJoin (k+1) x y) := by
  rw [thinProjectedSliceReadout,indicator_of_mem (show x∈thinAxialInterval D from hx),thinSliceRegion,cross_cut_box_region_carrier]
theorem thin_slice_readout_diff_uniform (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    {F : Point (k+3)→ℝ} (hF : Continuous F) :
    ∃ C : ℝ,0≤C ∧ ∀ t∈Ioc (0:ℝ) 1,∀ x : ℝ,
      ‖(thinProjectedSliceReadout k D ε t F x-thinProjectedSliceReadout k D ε 0 F x)/t‖≤
        (thinAxialInterval D).indicator (fun _=>C) x := by
  obtain ⟨C,hC,hCv⟩:=thin_slice_volume_uniform_diff k ε hε
  let P:=thinProjectedExpansion k D ε hD hε 1
  obtain ⟨M,hM⟩:=(P.compactClosure.image hF).isBounded.exists_norm_le
  refine ⟨max M 0*C,mul_nonneg (le_max_right _ _) hC,?_⟩
  intro t ht x
  by_cases hx : x∈thinAxialInterval D
  · have hx' : |x|<D/2:=hx
    let A:=thinSliceRegion k D ε x hD hε hx' 0
    let B:=thinSliceRegion k D ε x hD hε hx' t
    let f:=fun y=>F (axialJoin (k+1) x y)
    have hf : Continuous f := hF.comp (continuous_const.add (tailEmbed (k+1)).continuous)
    have hAB : A.carrier⊆B.carrier:=thin_slice_region_mono k hD hε hx' ht.1.le
    have hB1 : B.carrier⊆(thinSliceRegion k D ε x hD hε hx' 1).carrier:=thin_slice_region_mono k hD hε hx' ht.2
    have hfin (R : Region (k+2)) : (volume : Measure (Point (k+2))) R.carrier<⊤ :=
      (measure_mono subset_closure).trans_lt R.compactClosure.measure_lt_top
    rw [thin_slice_readout_inside k hD hε hx' t,thin_slice_readout_inside k hD hε hx' 0,indicator_of_mem hx]
    change ‖((∫ y in B.carrier,f y)-(∫ y in A.carrier,f y))/t‖≤_
    have hI : IntegrableOn f B.carrier := (cont_memLp_bounded_region B.compactClosure subset_closure B.open_carrier.measurableSet hf).integrable (by norm_num)
    rw [←integral_diff A.open_carrier.measurableSet hI hAB,norm_div]
    simp only [Real.norm_eq_abs,abs_of_pos ht.1]
    apply (div_le_iff₀ ht.1).2
    have H : ‖∫ y in B.carrier\A.carrier,f y‖≤max M 0*(volume : Measure (Point (k+2))).real (B.carrier\A.carrier) := by
      apply norm_setIntegral_le_of_norm_le_const ((measure_mono (show B.carrier\A.carrier⊆B.carrier from fun _ h=>h.1)).trans_lt (hfin B))
      intro y hy
      have hP : axialJoin (k+1) x y∈P.carrier := (thin_expanded_slice k hD hε 1 x y).2 ⟨hx',by
        have H' := hB1 hy.1
        rwa [thinSliceRegion,cross_cut_box_region_carrier] at H'⟩
      exact (hM _ (mem_image_of_mem _ (subset_closure hP))).trans (le_max_left _ _)
    have hV : (volume : Measure (Point (k+2))).real (B.carrier\A.carrier)≤C*t := by
      rw [Measure.real,measure_diff hAB A.open_carrier.measurableSet.nullMeasurableSet (hfin A).ne,
        ENNReal.toReal_sub_of_le (measure_mono hAB) (hfin B).ne]
      change (volume : Measure (Point (k+2))).real B.carrier-(volume : Measure (Point (k+2))).real A.carrier≤C*t
      rw [thin_slice_volume_real k hD hε hx' ht.1.le,thin_slice_volume_real k hD hε hx' le_rfl]
      have hs:=shape_bounds hD hx'.le
      have ha : thinSliceA D ε x∈Icc (0:ℝ) ε := by
        unfold thinSliceA
        exact ⟨mul_nonneg hε.le hs.1,by nlinarith [mul_le_mul_of_nonneg_left hs.2 hε.le]⟩
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCv _ ha t ⟨ht.1.le,ht.2⟩)
    exact H.trans (by calc
      max M 0*(volume : Measure (Point (k+2))).real (B.carrier\A.carrier) ≤ max M 0*(C*t) :=
        mul_le_mul_of_nonneg_left hV (le_max_right _ _)
      _ = max M 0*C*t := by ring)
  · simp [thinProjectedSliceReadout,indicator_of_notMem hx]
#print axioms thin_slice_region_mono
#print axioms thin_slice_readout_inside
#print axioms thin_slice_readout_diff_uniform
end RobinFull
