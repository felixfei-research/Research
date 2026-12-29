import ASEPFiniteRangeCylinderGraphExactPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeDriftCloudApply (ρ:ℝ) (S:Finset Site) (p:Site→ℝ) (k:Fin 2) (B:Finset Site):
    asepFiniteRangeDriftCloud ρ S p k B=∑z∈S,if B={squeezeSite z} then asepFiniteRangeDriftWeight ρ p k z else 0:=by
  unfold asepFiniteRangeDriftCloud asepFiniteDegreeOneSource
  rw [lp.coeFn_sum,Finset.sum_apply]
  simp_rw [lp.single_apply,Pi.single_apply]

theorem asepFiniteRangeDriftCloudSupport (ρ:ℝ) (S:Finset Site) (p:Site→ℝ) (k:Fin 2):
    ∀B,¬B⊆S.image squeezeSite→asepFiniteRangeDriftCloud ρ S p k B=0:=by
  intro B hB
  rw [asepFiniteRangeDriftCloudApply]
  apply Finset.sum_eq_zero
  intro z hz
  rw [if_neg (by intro h;apply hB;rw [h];exact Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨z,hz,rfl⟩))]

theorem asepFiniteRangeDriftCloudPhysicalEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (p:Site→ℝ) (k:Fin 2) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (S.image squeezeSite) (asepFiniteRangeDriftCloud ρ S p k) η=
      ((∑z∈S,p z*(actualPalmSiteAxis k z:ℝ)*(1-actualBulkOccupancy (η (squeezeSite z))))-
        (1-ρ)*asepFiniteRangeRateMean S p k:ℝ):=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  unfold actualCylinderEval
  simp_rw [asepFiniteRangeDriftCloudApply,Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold asepFiniteRangeRateMean
  push_cast
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have hmem:{squeezeSite z}∈(S.image squeezeSite).powerset:=
    Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨z,hz,rfl⟩))
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · simp only [if_true,Finset.prod_singleton]
    unfold asepFiniteRangeDriftWeight actualBulkCentered
    change ((-s*p z*(actualPalmSiteAxis k z:ℝ):ℝ):ℂ)*(((actualBulkOccupancy (η (squeezeSite z))-ρ)/s:ℝ):ℂ)=_
    push_cast
    have h0:(s:ℂ)≠0:=by exact_mod_cast hs.ne'
    field_simp
    ring
  · intro B hB hne
    simp [hne]

theorem asepFiniteRangeDriftCloudRateSub (ρ:ℝ) (S:Finset Site) (p q:Site→ℝ) (k:Fin 2):
    asepFiniteRangeDriftCloud ρ S (fun z=>p z-q z) k=
      asepFiniteRangeDriftCloud ρ S p k-asepFiniteRangeDriftCloud ρ S q k:=by
  apply lp.ext
  funext B
  change asepFiniteRangeDriftCloud ρ S (fun z=>p z-q z) k B=asepFiniteRangeDriftCloud ρ S p k B-asepFiniteRangeDriftCloud ρ S q k B
  simp only [asepFiniteRangeDriftCloudApply,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs
  · unfold asepFiniteRangeDriftWeight;push_cast;ring
  · ring

theorem asepFiniteRangeDriftCloudNearest (ρ:ℝ) (p:Site→ℝ) (k:Fin 2):
    asepFiniteRangeDriftCloud ρ asepFiniteRangeUnitSupport p k=actualPalmTaggedDriftCloud ρ (fun i=>p (asepFiniteRangeDirection i)) k:=by
  apply lp.ext
  funext B
  rw [asepFiniteRangeDriftCloudApply,actualPalmTaggedDriftCloudExact]
  unfold asepFiniteRangeUnitSupport actualPalmTaggedDriftCoeff
  rw [Finset.sum_image (fun a _ b _ he=>asepFiniteRangeDirectionInjective he)]
  apply Finset.sum_congr rfl
  intro i _
  rw [actualPalmNearestLandingDirection]
  rfl

theorem asepFiniteRangeDriftCloudEnlarge (ρ:ℝ) (V W:Finset Site) (hVW:V⊆W)
    (p:Site→ℝ) (hP:∀z∈W,z∉V→p z=0) (k:Fin 2):
    asepFiniteRangeDriftCloud ρ V p k=asepFiniteRangeDriftCloud ρ W p k:=by
  unfold asepFiniteRangeDriftCloud asepFiniteDegreeOneSource
  apply Finset.sum_subset hVW
  intro z hz hn
  unfold asepFiniteRangeDriftWeight
  rw [hP z hz hn]
  simp

#print axioms asepFiniteRangeDriftCloudNearest
#print axioms asepFiniteRangeDriftCloudEnlarge
#print axioms asepFiniteRangeDriftCloudApply
#print axioms asepFiniteRangeDriftCloudSupport
#print axioms asepFiniteRangeDriftCloudPhysicalEval
#print axioms asepFiniteRangeDriftCloudRateSub
end
end ASEPTwoPin
