import ASEP1DRankCorrectedArrowEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem markedRankLocal_supportPhysical (R L:ℤ) (hR:0≤R) (hL:0≤L) (u z:ℤ) (hU:|u|≤R+L) (hZ:|z|≤L):
    orderPhysicalSupport (R+2*L) (fun η=>markedRankLocal η u z):=by
  intro η ξ h
  have hV:|u+z|≤R+2*L:=(abs_add_le _ _).trans (by linarith)
  have hG:η∈orderArrowGateSet u z↔ξ∈orderArrowGateSet u z:=by
    unfold orderArrowGateSet
    simp only [Set.mem_setOf_eq,h u (by omega),h (u+z) hV]
  change markedRankLocal η u z=markedRankLocal ξ u z
  unfold markedRankLocal
  rw [if_congr hG rfl rfl]
  split_ifs with hg
  · congr 1
    unfold ordinaryRankIncrement
    by_cases hu0:u=0
    · subst u
      simp only [if_true,zero_add]
      have H:strictBetweenCount (palmOccupation η) 0 z=strictBetweenCount (palmOccupation ξ) 0 z:=by
        unfold strictBetweenCount
        apply Finset.sum_congr rfl
        intro x hx
        have HB:=Finset.mem_Ioo.mp hx
        have hzB:=abs_le.mp hZ
        have Hx:|x|≤R+2*L:=by rw [abs_le];omega
        simp only [occupationInt,h x Hx]
      rw [H]
    · rw [if_neg (Ne.symm hu0),if_neg (Ne.symm hu0)]
  · rfl
theorem rankCorrectedLineCoefficient_support (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (R L:ℤ) (hR:0≤R) (hL:0≤L)
    (hZ:∀z∈S,|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    orderPhysicalSupport (R+2*L) (rankCorrectedLineCoefficient S p R L F):=by
  intro η ξ h
  have he:F η=F ξ:=hF _ _ fun x hx=>h x (by omega)
  unfold rankCorrectedLineCoefficient
  apply Finset.sum_congr rfl;intro z hz
  congr 1
  apply Finset.sum_congr rfl;intro u hu
  have hU:|u|≤R+L:=abs_le.mpr (Finset.mem_Icc.mp hu)
  unfold rankCorrectedLocal
  have HH:markedRankLocal η u z=markedRankLocal ξ u z:=markedRankLocal_supportPhysical R L hR hL u z hU (hZ z hz) η ξ h
  rw [he,HH,
    hF _ _ (markedArrowUpdate_supportPhysical R L hL u z (fun h=>hS (h ▸ hz)) hU (hZ z hz) η ξ h)]
theorem rankCorrectedLineCoefficient_measurable (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (rankCorrectedLineCoefficient S p R L F):=by
  unfold rankCorrectedLineCoefficient
  apply Finset.measurable_sum;intro z hz
  apply measurable_const.mul
  apply Finset.measurable_sum;intro u hu
  exact (((markedRankLocal_measurable u z).add (hF.comp (markedArrowUpdate_measurable u z))).sub hF).pow_const 2
def rankCorrectedLineBound (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (C:ℝ):ℝ:=
  ∑z∈S,p z*∑u∈Finset.Icc (-(R+L)) (R+L),(localRankJumpBound u z+2*C)^2
theorem rankCorrectedLineCoefficient_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (R L:ℤ)
    (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (η:ℤ→Bool):
    |rankCorrectedLineCoefficient S p R L F η|≤rankCorrectedLineBound S p R L C:=by
  unfold rankCorrectedLineCoefficient rankCorrectedLineBound
  rw [abs_of_nonneg (Finset.sum_nonneg fun z _=>mul_nonneg (hp z) (Finset.sum_nonneg fun _ _=>sq_nonneg _))]
  apply Finset.sum_le_sum;intro z hz
  apply mul_le_mul_of_nonneg_left _ (hp z)
  apply Finset.sum_le_sum;intro u hu
  have H:|rankCorrectedLocal F u z η|≤localRankJumpBound u z+2*C:=by
    unfold rankCorrectedLocal
    calc
      _≤|markedRankLocal η u z+F (markedArrowUpdate u z η)|+|F η|:=abs_sub _ _
      _≤(|markedRankLocal η u z|+|F (markedArrowUpdate u z η)|)+|F η|:=add_le_add_right (abs_add_le _ _) _
      _≤_:=by linarith [markedRankLocal_bound η u z,hC (markedArrowUpdate u z η),hC η]
  exact sq_le_sq' ((neg_le_neg H).trans (neg_abs_le _)) ((le_abs_self _).trans H)
def rankCorrectedLineCylinder (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (R L:ℤ) (hR:0≤R) (hL:0≤L)
    (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):LineCylinderSpace:=
  ⟨rankCorrectedLineCoefficient S p R L F.1,rankCorrectedLineCoefficient_measurable S p R L F.1 F.2.1,
    ⟨rankCorrectedLineBound S p R L F.2.2.1.choose,rankCorrectedLineCoefficient_bound S p hp R L F.1 _ F.2.2.1.choose_spec⟩,
    R+2*L,by omega,rankCorrectedLineCoefficient_support S hS p R L hR hL hZ F.1 hF⟩
#print axioms markedRankLocal_supportPhysical
#print axioms rankCorrectedLineCoefficient_support
#print axioms rankCorrectedLineCoefficient_measurable
#print axioms rankCorrectedLineCoefficient_bound
#print axioms rankCorrectedLineCylinder
end
end ASEP1D
