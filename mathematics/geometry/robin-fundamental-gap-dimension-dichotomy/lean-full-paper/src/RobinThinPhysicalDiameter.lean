import RobinThinSmoothSpectrum
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology Pointwise
namespace RobinFull
open RobinThin RobinSmoothing
set_option maxHeartbeats 850000
theorem thin_coordinates_surjective (k : ℕ) : Function.Surjective (thinCoordinates k) :=
  (RobinCapsule.splitCoordinates (k+1)).surjective
theorem thin_coordinate_dist (k : ℕ) (u v : Point (k+3)) :
    thinEuclidDistance (thinCoordinates k u) (thinCoordinates k v)=dist u v := by
  have H:=thin_coordinates_norm_sq k (u-v)
  rw [map_sub] at H
  rw [EuclideanSpace.norm_sq_eq] at H
  simp only [Real.norm_eq_abs,sq_abs,Prod.snd_sub,Prod.fst_sub,PiLp.sub_apply] at H
  unfold thinEuclidDistance
  rw [add_comm, H,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),dist_eq_norm]
theorem thin_preimage_actual_diam (k : ℕ) (S : Set (ThinPoint k))
    (hN : S.Nonempty) (hB : Bornology.IsBounded ((thinCoordinates k) ⁻¹' S)) :
    diam ((thinCoordinates k) ⁻¹' S)=sSup (domainDistances S) := by
  let T:= (thinCoordinates k) ⁻¹' S
  have hD : BddAbove (domainDistances S) := by
    refine ⟨diam T,?_⟩
    rintro x ⟨u,hu,v,hv,rfl⟩
    obtain ⟨u',rfl⟩:=thin_coordinates_surjective k u
    obtain ⟨v',rfl⟩:=thin_coordinates_surjective k v
    rw [thin_coordinate_dist]
    exact dist_le_diam_of_mem hB hu hv
  obtain ⟨a,ha⟩:=hN
  have hDN : (domainDistances S).Nonempty := ⟨_,a,ha,a,ha,rfl⟩
  have hSup : 0≤sSup (domainDistances S) := by
    apply (Real.sqrt_nonneg _).trans
    exact le_csSup hD ⟨a,ha,a,ha,rfl⟩
  apply le_antisymm (diam_le_of_forall_dist_le hSup ?_) (csSup_le hDN ?_)
  · intro u hu v hv
    rw [←thin_coordinate_dist k]
    exact le_csSup hD ⟨_,hu,_,hv,rfl⟩
  · rintro x ⟨u,hu,v,hv,rfl⟩
    obtain ⟨u',rfl⟩:=thin_coordinates_surjective k u
    obtain ⟨v',rfl⟩:=thin_coordinates_surjective k v
    rw [thin_coordinate_dist]
    exact dist_le_diam_of_mem hB hu hv
theorem thin_raw_actual_diam (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    diam (thinPhysicalRegion k D ε hD hε).carrier=thinRawDiameter k D ε :=
  thin_preimage_actual_diam k _ ⟨0,thinCutCube_origin k hD hε⟩ (thinPhysicalRegion k D ε hD hε).bounded
theorem thin_smooth_actual_diam (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (n : ℕ) :
    diam (thinRawSmoothRegion k D ε hD hε n).carrier=smoothedDiameter k D ε n :=
  thin_preimage_actual_diam k _ ⟨0,approximant_at_origin k hD hε n⟩ (thinRawSmoothRegion k D ε hD hε n).bounded
theorem scaled_actual_diam {dim : ℕ} [Nontrivial (Point dim)] (K : Region dim) (a : ℝ) (ha : 0<a) :
    diam (scaledRegion K a ha).carrier=a*diam K.carrier := by
  let T:=(scaledRegion K a ha).carrier
  have H (x y : Point dim) : dist (a•x) (a•y)=a*dist x y := by
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,dist_eq_norm]
  apply le_antisymm (diam_le_of_forall_dist_le (mul_nonneg ha.le diam_nonneg) ?_) ?_
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [H]
    exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem K.bounded hu hv) ha.le
  · have h:diam K.carrier≤diam T/a := by
      apply diam_le_of_forall_dist_le (div_nonneg diam_nonneg ha.le)
      intro x hx y hy
      apply (le_div_iff₀ ha).2
      have H':dist (a•x) (a•y)≤diam T:= dist_le_diam_of_mem (scaledRegion K a ha).bounded ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      rw [H,mul_comm a] at H'
      exact H'
    linarith only [(le_div_iff₀ ha).1 h]
theorem thin_smooth_scale_actual_diam (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (n : ℕ) :
    diam (thinSmoothScale k D ε hD hε n).region.carrier=D := by
  unfold thinSmoothScale scaledCentered
  rw [scaled_actual_diam]
  change D/smoothedDiameter k D ε n * diam (thinRawSmoothRegion k D ε hD hε n).carrier=D
  rw [thin_smooth_actual_diam,div_mul_cancel₀ _ (smoothed_diameter_positive k hD hε n).ne']
#print axioms thin_coordinates_surjective
#print axioms thin_coordinate_dist
#print axioms thin_preimage_actual_diam
#print axioms thin_raw_actual_diam
#print axioms thin_smooth_actual_diam
#print axioms scaled_actual_diam
#print axioms thin_smooth_scale_actual_diam
end RobinFull
