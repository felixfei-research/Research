import RobinCrossCutWalls
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1000000
def crossExpandS (t : ℝ) : ℝ := 1+max t 0
def crossExpandA (a t : ℝ) : ℝ := a+(2-Real.sqrt 2)*max t 0
theorem cross_expand_params {a : ℝ} (ha0 : 0≤a) (ha : a≤1/10) (t : ℝ) :
    0<crossExpandS t ∧ 0≤crossExpandA a t ∧ crossExpandA a t≤crossExpandS t := by
  have h0 : 0≤max t 0:=le_max_right _ _
  have hsq := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
  have hsn := Real.sqrt_nonneg (2:ℝ)
  have hq : 0≤2-Real.sqrt 2 := by nlinarith
  have hq1 : 2-Real.sqrt 2≤1 := by nlinarith
  unfold crossExpandS crossExpandA
  refine ⟨by linarith,add_nonneg ha0 (mul_nonneg hq h0),?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hq1) h0]
def crossExpandedRegion (k : ℕ) (a : ℝ) (ha0 : 0≤a) (ha : a≤1/10) (t : ℝ) : Region (k+2) :=
  crossCutBoxRegion k (crossExpandS t) (crossExpandA a t) (cross_expand_params ha0 ha t).1 (cross_expand_params ha0 ha t).2.2

theorem cross_expanded_wall (k : ℕ) {a t : ℝ} (ha0 : 0≤a) (ha : a≤1/10) (ht : 0<t) :
    (crossExpandedRegion k a ha0 ha t).carrier={z | ∀ j,crossWallL k j z<crossWallB k 1 a j+t*‖crossWallL k j‖} := by
  rw [crossExpandedRegion,cross_cut_box_region_carrier,cross_cut_box_wall_eq]
  ext z
  apply forall_congr'
  intro j
  rcases j with ⟨i,s⟩|⟨s,r⟩
  · rw [crossWallB,crossWallB,cross_wall_norm_coord]
    simp [crossExpandS,max_eq_left ht.le]
  · rw [crossWallB,crossWallB,cross_wall_norm_diag,crossExpandS,crossExpandA,max_eq_left ht.le]
    have he : 2*(1+t)-(a+(2-Real.sqrt 2)*t)=2*1-a+t*Real.sqrt 2 := by ring
    rw [he]

def crossVolumePolynomial (k : ℕ) (a t : ℝ) : ℝ :=
  (4*(1+t)^2-2*(a+(2-Real.sqrt 2)*t)^2)*(2*(1+t))^k
theorem cross_expanded_volume (k : ℕ) {a t : ℝ} (ha0 : 0≤a) (ha : a≤1/10) (ht : 0<t) :
    (BulkMeasure (crossExpandedRegion k a ha0 ha t).carrier).real univ=crossVolumePolynomial k a t := by
  unfold Measure.real BulkMeasure
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,crossExpandedRegion,cross_cut_box_region_carrier,
    cross_cut_box_volume k (cross_expand_params ha0 ha t).1 (cross_expand_params ha0 ha t).2.1 (cross_expand_params ha0 ha t).2.2,
    ENNReal.toReal_ofReal]
  · simp [crossVolumePolynomial,crossExpandS,crossExpandA,max_eq_left ht.le]
  · obtain ⟨hs,ha0',ha'⟩:=cross_expand_params ha0 ha t
    exact mul_nonneg (by nlinarith [mul_nonneg ha0' (sub_nonneg.mpr ha')]) (by positivity)
theorem cross_volume_polynomial_derivative (k : ℕ) (a : ℝ) :
    HasDerivAt (crossVolumePolynomial k a)
      ((8-4*(2-Real.sqrt 2)*a)*(2:ℝ)^k+(4-2*a^2)*(k:ℝ)*(2:ℝ)^k) 0 := by
  have h1 : HasDerivAt (fun t : ℝ=>1+t) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add 1
  have h2 : HasDerivAt (fun t : ℝ=>a+(2-Real.sqrt 2)*t) (2-Real.sqrt 2) 0 := by
    simpa only [mul_one] using ((hasDerivAt_id (0:ℝ)).const_mul (2-Real.sqrt 2)).const_add a
  have H := (((h1.pow 2).const_mul 4).sub ((h2.pow 2).const_mul 2)).mul ((h1.const_mul 2).pow k)
  have H' : (k:ℝ)*(2:ℝ)^(k-1)*2=(k:ℝ)*(2:ℝ)^k := by
    cases k with
    | zero => norm_num
    | succ k => rw [Nat.succ_sub_one,pow_succ]; ring
  simp only [add_zero,one_pow,mul_one,zero_add,mul_zero,sub_zero,Pi.pow_apply] at H
  convert H using 1
  simp only [Pi.sub_apply,zero_add,zero_mul,add_zero,one_pow,mul_one,Nat.reduceSub,pow_one]
  rw [H']
  ring
theorem cross_cut_perimeter_real (k : ℕ) {a : ℝ} (ha0 : 0≤a) (ha : a≤1/10) :
    (surfaceMeasure (crossCutCentered k a ha)).real univ=
      (8-4*(2-Real.sqrt 2)*a)*(2:ℝ)^k+(4-2*a^2)*(k:ℝ)*(2:ℝ)^k := by
  let K := crossCutCentered k a ha
  let D := crossExpandedRegion k a ha0 ha
  have hc : (0:Point (k+2))∈K.region.carrier := K.inside
  have hD (t : ℝ) : (0:Point (k+2))∈(D t).carrier :=
    cross_cut_box_region_origin k _ _ (cross_expand_params ha0 ha t).1 (cross_expand_params ha0 ha t).2.2
  have hb (j : CrossFace k) : 0<crossWallB k 1 a j := by rcases j with j|j <;> simp [crossWallB] <;> linarith
  have hK : K.region.carrier={z | ∀ j,crossWallL k j z<crossWallB k 1 a j} := by
    have H := cross_cut_box_wall_eq k 1 a
    change crossCut k a=_
    rw [←H]
    ext z
    simp [crossCut,crossCutBox]
  have hPos : ∀ᶠ t : ℝ in 𝓝[>](0:ℝ),t∈Ioi 0 := self_mem_nhdsWithin
  have hDc : ∀ᶠ t : ℝ in 𝓝[>] 0,(D t).carrier={z | ∀ j,crossWallL k j z<crossWallB k 1 a j+t*‖crossWallL k j‖} :=
    hPos.mono fun t ht=>cross_expanded_wall k ha0 ha ht
  have H := polytope_volume_surface_derivative K.region hc (by omega) D hD (crossWallL k) (crossWallB k 1 a) hb hK hDc
  have hV0 : (BulkMeasure K.region.carrier).real univ=crossVolumePolynomial k a 0 := by
    change (BulkMeasure (crossCutRegion k a ha).carrier).real univ=_
    rw [cross_cut_volume_real k ha0 ha]
    simp [crossVolumePolynomial]
  have H' : Tendsto (fun t : ℝ=>(crossVolumePolynomial k a t-crossVolumePolynomial k a 0)/t) (𝓝[>](0:ℝ))
      (𝓝 ((surfaceMeasure (⟨K.region,0,hc⟩ : CenteredRegion (k+2))).real univ)) := by
    apply H.congr'
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>](0:ℝ),t∈Ioi 0)] with t ht
    rw [cross_expanded_volume k ha0 ha ht,hV0]
  have hd := (cross_volume_polynomial_derivative k a).tendsto_slope_zero_right
  have hd' : Tendsto (fun t : ℝ=>(crossVolumePolynomial k a t-crossVolumePolynomial k a 0)/t) (𝓝[>](0:ℝ))
      (𝓝 ((8-4*(2-Real.sqrt 2)*a)*(2:ℝ)^k+(4-2*a^2)*(k:ℝ)*(2:ℝ)^k)) := by
    simpa only [zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using hd
  exact tendsto_nhds_unique H' hd'
#print axioms cross_expanded_wall
#print axioms cross_expanded_volume
#print axioms cross_volume_polynomial_derivative
#print axioms cross_cut_perimeter_real
end RobinFull
