import ChasmanActualBallL2

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1300000

def plateGridMeans {d n:ℕ}(F:(Fin d→ℝ)→ℝ):(Fin d→Fin (2*n))→ℝ:=
  fun z=>plateCellMean (plateGridCell z) F

lemma plate_grid_mean_vector_bounded {d n:ℕ}
    (F:ℕ→(Fin d→ℝ)→ℝ)(hF:∀k,MemLp (F k) 2 (volume.restrict (actualOriginBall d)))
    {M:ℝ}(hM:0≤M)(hMass:∀k,(∫x in actualOriginBall d,(F k x)^2)≤M):
    Bornology.IsBounded (Set.range (fun k=>plateGridMeans (n:=n) (F k))):=by
  let C (z:Fin d→Fin (2*n)):=Real.sqrt (M/volume.real (plateGridCell z))
  let B:=∑z:Fin d→Fin (2*n),C z
  have hC(z:Fin d→Fin (2*n)):0≤C z:=Real.sqrt_nonneg _
  have hB:0≤B:=Finset.sum_nonneg (fun z _=>hC z)
  apply (show Bornology.IsBounded (Metric.closedBall (0:(Fin d→Fin (2*n))→ℝ) B) from Metric.isBounded_closedBall).subset
  rintro _ ⟨k,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg hB).2
  intro z
  have hCZ:C z≤B:=Finset.single_le_sum (fun w _=>hC w) (Finset.mem_univ z)
  apply le_trans _ hCZ
  change ‖plateCellMean (plateGridCell z) (F k)‖≤C z
  let S:=plateGridCell z
  let V:=volume.real S
  have hV:0≤V:=measureReal_nonneg
  by_cases h0:V=0
  · simp [plateCellMean,show volume.real (plateGridCell z)=0 from h0,C]
  · have hpos:0<V:=lt_of_le_of_ne hV (Ne.symm h0)
    have hS:S⊆actualOriginBall d:=inter_subset_left
    have hb:Bornology.IsBounded S:=(actual_radiusBall_bounded d 1).subset
      (by simpa only [actual_originBall_eq_radiusBall] using hS)
    have hm:volume.restrict S≤volume.restrict (actualOriginBall d):=Measure.restrict_mono hS le_rfl
    have H:=plate_cell_mean_mass_bound hb (F k) ((hF k).mono_measure hm)
    have H2: (∫x in S,(F k x)^2)≤M:=
      (integral_mono_measure hm (Eventually.of_forall (fun x=>sq_nonneg _)) (hF k).integrable_sq).trans (hMass k)
    have H3:(plateCellMean S (F k))^2≤M/V:=(le_div_iff₀ hpos).2 (by linarith only [H,H2])
    rw [Real.norm_eq_abs]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    change |plateCellMean S (F k)|^2≤(Real.sqrt (M/V))^2
    rw [sq_abs,Real.sq_sqrt (div_nonneg hM hV)]
    exact H3

lemma plate_grid_mean_vector_finite_cover {d n:ℕ}
    (F:ℕ→(Fin d→ℝ)→ℝ)(hF:∀k,MemLp (F k) 2 (volume.restrict (actualOriginBall d)))
    {M:ℝ}(hM:0≤M)(hMass:∀k,(∫x in actualOriginBall d,(F k x)^2)≤M)
    {η:ℝ}(hη:0<η):
    ∃ t:Finset ℕ,∀ k,∃ l∈t,∀z:Fin d→Fin (2*n),
      |plateCellMean (plateGridCell z) (F k)-plateCellMean (plateGridCell z) (F l)|≤η:=by
  classical
  let v:ℕ→(Fin d→Fin (2*n))→ℝ:=fun k=>plateGridMeans (F k)
  have hB:Bornology.IsBounded (Set.range v):=plate_grid_mean_vector_bounded F hF hM hMass
  have hT:TotallyBounded (Set.range v):=(hB.isCompact_closure.totallyBounded).subset subset_closure
  obtain ⟨s,hs,hfin,hcover⟩:=hT.exists_subset (Metric.uniformity_basis_dist.mem_iff.mpr
    ⟨η,hη,Subset.rfl⟩)
  let pick:( (Fin d→Fin (2*n))→ℝ)→ℕ:=fun y=>if h:y∈Set.range v then Classical.choose h else 0
  have hPick(y:((Fin d→Fin (2*n))→ℝ))(hy:y∈s):v (pick y)=y:=by
    have H:=hs hy
    simp only [pick,dif_pos H]
    exact Classical.choose_spec H
  refine ⟨hfin.toFinset.image pick,?_⟩
  intro k
  have H:=hcover (mem_range_self k)
  simp only [Set.mem_iUnion,Set.mem_setOf_eq] at H
  obtain ⟨y,hy,hky⟩:=H
  refine ⟨pick y,Finset.mem_image.mpr ⟨y,hfin.mem_toFinset.mpr hy,rfl⟩,?_⟩
  intro z
  change dist (v k) y<η at hky
  rw [←hPick y hy,dist_eq_norm] at hky
  have h:‖(v k-v (pick y)) z‖≤‖v k-v (pick y)‖:=norm_le_pi_norm _ _
  simpa only [Pi.sub_apply,Real.norm_eq_abs,v,plateGridMeans] using (h.trans hky.le)

#print axioms plate_grid_mean_vector_finite_cover
end
end ChasmanFreePlate
