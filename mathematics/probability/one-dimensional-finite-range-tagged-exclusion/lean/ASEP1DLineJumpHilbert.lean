import ASEP1DGenericHilbertWeakSubsequence
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
abbrev LineJumpL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ):=lp (fun _:S×ℤ=>LineL2 ρ hρ hρ1) 2
def lineJumpRaw (m:Bool) (p:ℤ→ℝ) (F:LineCylinderSpace) (u z:ℤ) (η:ℤ→Bool):ℝ:=
  Real.sqrt (p z)*((if m then F.1 (markedArrowUpdate u z η) else F.1 (orderArrowUpdate η u z))-F.1 η)
theorem lineJumpRaw_memLp (m:Bool) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (F:LineCylinderSpace) (u z:ℤ):
    MemLp (lineJumpRaw m p F u z) 2 (palmMeasure ρ hρ hρ1):=by
  haveI:IsProbabilityMeasure (palmMeasure ρ hρ hρ1):=palmMeasure_probability ρ hρ hρ1
  obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
  have hMeas:Measurable (lineJumpRaw m p F u z):=by
    cases m
    · exact measurable_const.mul ((hM.comp (orderArrowUpdate_measurable u z)).sub hM)
    · exact measurable_const.mul ((hM.comp (markedArrowUpdate_measurable u z)).sub hM)
  apply MemLp.of_bound hMeas.stronglyMeasurable.aestronglyMeasurable (Real.sqrt (p z)*(2*C))
  apply Eventually.of_forall
  intro η
  unfold lineJumpRaw
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left ((abs_sub _ _).trans _) (Real.sqrt_nonneg _)
  have H:|(if m then F.1 (markedArrowUpdate u z η) else F.1 (orderArrowUpdate η u z))|≤C:=by cases m <;> simp only [Bool.false_eq_true,if_false,if_true] <;> exact hC _
  linarith [hC η]
def lineJumpCoord (m:Bool) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (F:LineCylinderSpace) (u z:ℤ):LineL2 ρ hρ hρ1:=
  (lineJumpRaw_memLp m ρ hρ hρ1 p F u z).toLp _
theorem lineJumpCoord_far (m:Bool) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (F:LineCylinderSpace) (R:ℤ) (hR:0≤R) (hF:orderPhysicalSupport R F.1)
    (u z:ℤ) (hz:z≠0) (hFar:R+|z| < |u|):lineJumpCoord m ρ hρ hρ1 p F u z=0:=by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (lineJumpRaw_memLp m ρ hρ hρ1 p F u z),Lp.coeFn_zero ℝ 2 (palmMeasure ρ hρ hρ1),ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η h1 h0 hr hl
  change (lineJumpCoord m ρ hρ hρ1 p F u z) η=lineJumpRaw m p F u z η at h1
  rw [h1,h0]
  unfold lineJumpRaw
  cases m
  · simp only [Bool.false_eq_true,if_false,orderArrowUpdate_farPhysical R F.1 hF hR η u z hFar,sub_self,mul_zero];rfl
  · simp only [if_true,markedRestore_far η ⟨hr,hl⟩ u z hz (by omega),orderArrowUpdate_farPhysical R F.1 hF hR η u z hFar,sub_self,mul_zero];rfl
def lineJumpVector (m:Bool) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (L:ℤ) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace):LineJumpL2 ρ hρ hρ1 S:=by
  let X:=fun e:S×ℤ=>lineJumpCoord m ρ hρ hρ1 p F e.2 e.1
  have H:∀e∉(Finset.univ.product (Finset.Icc (-(physicalCylinderRadius F+L)) (physicalCylinderRadius F+L)) :Finset (S×ℤ)),X e=0:=by
    intro e he
    have hFar:physicalCylinderRadius F+L< |e.2|:=by
      by_contra! H
      exact he (Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_Icc.mpr (abs_le.mp H)⟩)
    exact lineJumpCoord_far m ρ hρ hρ1 p F _ (physicalCylinderRadius_spec F).1 (physicalCylinderRadius_spec F).2 e.2 e.1 (fun h=>hS (h ▸ e.1.property)) (by have H:=hZ _ e.1.property;omega)
  refine ⟨X,memℓp_gen ?_⟩
  apply summable_of_ne_finset_zero (s:=Finset.univ.product (Finset.Icc (-(physicalCylinderRadius F+L)) (physicalCylinderRadius F+L)))
  intro e he
  rw [H e he,norm_zero,ENNReal.toReal_ofNat]
  norm_num
theorem lineJumpCoord_normSq (m:Bool) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (F:LineCylinderSpace) (u z:ℤ):
    ‖lineJumpCoord m ρ hρ hρ1 p F u z‖^2=p z*(∫η,((if m then F.1 (markedArrowUpdate u z η) else F.1 (orderArrowUpdate η u z))-F.1 η)^2∂palmMeasure ρ hρ hρ1):=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  have H:(∫η,inner ℝ ((lineJumpCoord m ρ hρ hρ1 p F u z) η) ((lineJumpCoord m ρ hρ hρ1 p F u z) η)∂palmMeasure ρ hρ hρ1)=
    ∫η,p z*((if m then F.1 (markedArrowUpdate u z η) else F.1 (orderArrowUpdate η u z))-F.1 η)^2∂palmMeasure ρ hρ hρ1:=by
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (lineJumpRaw_memLp m ρ hρ hρ1 p F u z)] with η hη
    change (lineJumpCoord m ρ hρ hρ1 p F u z) η=lineJumpRaw m p F u z η at hη
    rw [hη,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    unfold lineJumpRaw
    rw [mul_pow,Real.sq_sqrt (hp z)]
  rw [H,integral_const_mul]
#print axioms lineJumpRaw_memLp
#print axioms lineJumpCoord_far
#print axioms lineJumpCoord_normSq
end
end ASEP1D
