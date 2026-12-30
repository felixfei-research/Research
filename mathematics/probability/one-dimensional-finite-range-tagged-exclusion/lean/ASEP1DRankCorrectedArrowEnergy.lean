import ASEP1DRankCorrectedPhysicalCoefficient
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
theorem rankCorrectedArrow_coordAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (F:LineCylinderSpace) (u z:ℤ):
    ∀ᵐη∂palmMeasure ρ hρ hρ1,
      (rankRawArrowCoord ρ hρ hρ1 p u z+lineJumpCoord true ρ hρ hρ1 p F u z) η=Real.sqrt (p z)*rankCorrectedLocal F.1 u z η:=by
  filter_upwards [MemLp.coeFn_toLp (rankRawArrow_memLp ρ hρ hρ1 p u z),MemLp.coeFn_toLp (lineJumpRaw_memLp true ρ hρ hρ1 p F u z),
    Lp.coeFn_add (rankRawArrowCoord ρ hρ hρ1 p u z) (lineJumpCoord true ρ hρ hρ1 p F u z)] with η h1 h2 h3
  change rankRawArrowCoord ρ hρ hρ1 p u z η=_ at h1
  change lineJumpCoord true ρ hρ hρ1 p F u z η=_ at h2
  rw [h3,Pi.add_apply,h1,h2]
  simp only [rankRawArrow,lineJumpRaw,if_true,rankCorrectedLocal]
  ring
theorem rankCorrectedArrow_coordNormSq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (F:LineCylinderSpace) (u z:ℤ):
    ‖rankRawArrowCoord ρ hρ hρ1 p u z+lineJumpCoord true ρ hρ hρ1 p F u z‖^2=
      p z*(∫η,(rankCorrectedLocal F.1 u z η)^2∂palmMeasure ρ hρ hρ1):=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  have H:(∫η,inner ℝ ((rankRawArrowCoord ρ hρ hρ1 p u z+lineJumpCoord true ρ hρ hρ1 p F u z) η) ((rankRawArrowCoord ρ hρ hρ1 p u z+lineJumpCoord true ρ hρ hρ1 p F u z) η)∂palmMeasure ρ hρ hρ1)=
      ∫η,p z*(rankCorrectedLocal F.1 u z η)^2∂palmMeasure ρ hρ hρ1:=by
    apply integral_congr_ae
    filter_upwards [rankCorrectedArrow_coordAE ρ hρ hρ1 p F u z] with η hη
    rw [hη,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (hp z)]
  rw [H,integral_const_mul]
theorem rankCorrectedLocal_square_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (u z:ℤ):
    Integrable (fun η=>(rankCorrectedLocal F.1 u z η)^2) (palmMeasure ρ hρ hρ1):=by
  haveI:IsProbabilityMeasure (palmMeasure ρ hρ hρ1):=palmMeasure_probability ρ hρ hρ1
  obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
  have hMeas:Measurable (rankCorrectedLocal F.1 u z):=
    ((markedRankLocal_measurable u z).add (hM.comp (markedArrowUpdate_measurable u z))).sub hM
  apply Integrable.of_bound (hMeas.pow_const 2).stronglyMeasurable.aestronglyMeasurable ((localRankJumpBound u z+2*C)^2)
  apply Eventually.of_forall
  intro η
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have H:|rankCorrectedLocal F.1 u z η|≤localRankJumpBound u z+2*C:=by
    unfold rankCorrectedLocal
    calc
      _≤|markedRankLocal η u z+F.1 (markedArrowUpdate u z η)|+|F.1 η|:=abs_sub _ _
      _≤(|markedRankLocal η u z|+|F.1 (markedArrowUpdate u z η)|)+|F.1 η|:=add_le_add_right (abs_add_le _ _) _
      _≤_:=by linarith [markedRankLocal_bound η u z,hC (markedArrowUpdate u z η),hC η]
  exact sq_le_sq' ((neg_le_neg H).trans (neg_abs_le _)) ((le_abs_self _).trans H)
theorem rankCorrectedArrowVector_normSq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L R:ℤ) (hL:0≤L) (hR:0≤R) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    ‖rankRawArrowVector ρ hρ hρ1 S p L hZ+lineJumpVector true ρ hρ hρ1 S hS p L hZ F‖^2=
      ∫η,rankCorrectedLineCoefficient S p R L F.1 η∂palmMeasure ρ hρ hρ1:=by
  let V:=rankRawArrowVector ρ hρ hρ1 S p L hZ+lineJumpVector true ρ hρ hρ1 S hS p L hZ F
  let A:Finset (S×ℤ):=Finset.univ.product (Finset.Icc (-(R+L)) (R+L))
  change ‖V‖^2=_
  have e:‖V‖^2=∑'e:S×ℤ,‖V e‖^2:=by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ENNReal).toReal) V
  rw [e,tsum_eq_sum (s:=A)]
  · unfold A
    refine (Finset.sum_product (Finset.univ:Finset S) (Finset.Icc (-(R+L)) (R+L)) (fun e=>‖V e‖^2)).trans ?_
    have hEq:∀e:S×ℤ,‖V e‖^2=p e.1*(∫η,(rankCorrectedLocal F.1 e.2 e.1 η)^2 ∂palmMeasure ρ hρ hρ1):=by
      intro e
      change ‖rankRawArrowCoord ρ hρ hρ1 p e.2 e.1+lineJumpCoord true ρ hρ hρ1 p F e.2 e.1‖^2=_
      exact rankCorrectedArrow_coordNormSq ρ hρ hρ1 p hp F e.2 e.1
    simp_rw [hEq]
    change (∑z:S,∑u∈Finset.Icc (-(R+L)) (R+L),p z*(∫η,(rankCorrectedLocal F.1 u z η)^2 ∂palmMeasure ρ hρ hρ1))=_
    unfold rankCorrectedLineCoefficient
    rw [integral_finset_sum]
    · refine (Finset.sum_coe_sort S (fun z:ℤ=>∑u∈Finset.Icc (-(R+L)) (R+L),p z*(∫η,(rankCorrectedLocal F.1 u z η)^2∂palmMeasure ρ hρ hρ1))).trans ?_
      apply Finset.sum_congr rfl
      intro z hz
      rw [integral_const_mul,integral_finset_sum,Finset.mul_sum]
      exact fun u hu=>rankCorrectedLocal_square_integrable ρ hρ hρ1 F u z
    · intro z hz
      exact (integrable_finset_sum _ (fun u hu=>rankCorrectedLocal_square_integrable ρ hρ hρ1 F u z)).const_mul _
  · intro e he
    have hFar:R+L< |e.2|:=by by_contra! H;exact he (Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_Icc.mpr (abs_le.mp H)⟩)
    change ‖rankRawArrowCoord ρ hρ hρ1 p e.2 e.1+lineJumpCoord true ρ hρ hρ1 p F e.2 e.1‖^2=0
    rw [rankRawArrowCoord_far ρ hρ hρ1 p e.2 e.1 (by linarith [hZ _ e.1.property]),
      lineJumpCoord_far true ρ hρ hρ1 p F R hR hF e.2 e.1 (fun h=>hS (h ▸ e.1.property)) (by linarith [hZ _ e.1.property]),add_zero,norm_zero]
    norm_num
#print axioms rankCorrectedArrow_coordAE
#print axioms rankCorrectedArrow_coordNormSq
#print axioms rankCorrectedLocal_square_integrable
#print axioms rankCorrectedArrowVector_normSq
end
end ASEP1D
