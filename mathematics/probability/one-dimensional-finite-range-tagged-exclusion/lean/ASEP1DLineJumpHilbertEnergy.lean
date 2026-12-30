import ASEP1DLineJumpHilbert
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem lineJumpVector_normSq (m:Bool) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace):
    ‖lineJumpVector m ρ hρ hρ1 S hS p L hZ F‖^2=
      -2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ F)):=by
  let R:=physicalCylinderRadius F
  let V:=lineJumpVector m ρ hρ hρ1 S hS p L hZ F
  let A:Finset (S×ℤ):=Finset.univ.product (Finset.Icc (-(R+L)) (R+L))
  have hR:0≤R:=(physicalCylinderRadius_spec F).1
  have hRF:orderPhysicalSupport R F.1:=(physicalCylinderRadius_spec F).2
  change ‖V‖^2=_
  rw [lineGenerator_energyIdentity m S hS ρ hρ hρ1 p hp hpos L R hL hR hZ F hRF]
  have e:‖V‖^2=∑'e:S×ℤ,‖V e‖^2:=by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ENNReal).toReal) V
  rw [e,tsum_eq_sum (s:=A)]
  · unfold A
    refine (Finset.sum_product (Finset.univ:Finset S) (Finset.Icc (-(R+L)) (R+L)) (fun e=>‖V e‖^2)).trans ?_
    have hEq:∀e:S×ℤ,‖V e‖^2=p e.1*(∫η,((if m then F.1 (markedArrowUpdate e.2 e.1 η) else F.1 (orderArrowUpdate η e.2 e.1))-F.1 η)^2∂palmMeasure ρ hρ hρ1):=fun e=>lineJumpCoord_normSq m ρ hρ hρ1 p hp F e.2 e.1
    simp_rw [hEq]
    change (∑z:S,∑u∈Finset.Icc (-(R+L)) (R+L),p z*(∫η,((if m then F.1 (markedArrowUpdate u z η) else F.1 (orderArrowUpdate η u z))-F.1 η)^2 ∂palmMeasure ρ hρ hρ1))=_
    unfold lineArrowSquare
    rw [integral_finset_sum]
    · refine (Finset.sum_coe_sort S (fun z:ℤ=>∑u∈Finset.Icc (-(R+L)) (R+L),p z*(∫η,((if m then F.1 (markedArrowUpdate u z η) else F.1 (orderArrowUpdate η u z))-F.1 η)^2∂palmMeasure ρ hρ hρ1))).trans ?_
      apply Finset.sum_congr rfl
      intro z hz
      rw [integral_const_mul,integral_finset_sum,Finset.mul_sum]
      intro u hu
      obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
      cases m <;> simp only [Bool.false_eq_true,if_false,if_true] <;> exact boundedDifference_square_integrable ρ hρ hρ1 _ hM C hC _ _ (by first | exact orderArrowUpdate_measurable u z | exact markedArrowUpdate_measurable u z) measurable_id
    · intro z hz
      apply Integrable.const_mul
      apply integrable_finset_sum
      intro u hu
      obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
      cases m <;> simp only [Bool.false_eq_true,if_false,if_true] <;> exact boundedDifference_square_integrable ρ hρ hρ1 _ hM C hC _ _ (by first | exact orderArrowUpdate_measurable u z | exact markedArrowUpdate_measurable u z) measurable_id
  · intro e he
    have hFar:R+L< |e.2|:=by by_contra! H;exact he (Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_Icc.mpr (abs_le.mp H)⟩)
    change ‖lineJumpCoord m ρ hρ hρ1 p F e.2 e.1‖^2=0
    rw [lineJumpCoord_far m ρ hρ hρ1 p F R hR hRF e.2 e.1 (fun h=>hS (h ▸ e.1.property)) (by have H:=hZ _ e.1.property;omega),norm_zero]
    norm_num
theorem lineJumpVector_sub (m:Bool) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (L:ℤ) (hZ:∀z∈S,|z|≤L) (F G:LineCylinderSpace):
    lineJumpVector m ρ hρ hρ1 S hS p L hZ (F-G)=lineJumpVector m ρ hρ hρ1 S hS p L hZ F-lineJumpVector m ρ hρ hρ1 S hS p L hZ G:=by
  apply lp.ext
  funext e
  rw [lp.coeFn_sub,Pi.sub_apply]
  change lineJumpCoord m ρ hρ hρ1 p (F-G) e.2 e.1=lineJumpCoord m ρ hρ hρ1 p F e.2 e.1-lineJumpCoord m ρ hρ hρ1 p G e.2 e.1
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (lineJumpRaw_memLp m ρ hρ hρ1 p (F-G) e.2 e.1),MemLp.coeFn_toLp (lineJumpRaw_memLp m ρ hρ hρ1 p F e.2 e.1),MemLp.coeFn_toLp (lineJumpRaw_memLp m ρ hρ hρ1 p G e.2 e.1),Lp.coeFn_sub (lineJumpCoord m ρ hρ hρ1 p F e.2 e.1) (lineJumpCoord m ρ hρ hρ1 p G e.2 e.1)] with η h1 h2 h3 h4
  rw [h4]
  change (lineJumpCoord m ρ hρ hρ1 p (F-G) e.2 e.1) η=_ at h1
  change (lineJumpCoord m ρ hρ hρ1 p F e.2 e.1) η=_ at h2
  change (lineJumpCoord m ρ hρ hρ1 p G e.2 e.1) η=_ at h3
  change (lineJumpCoord m ρ hρ hρ1 p (F-G) e.2 e.1) η=(lineJumpCoord m ρ hρ hρ1 p F e.2 e.1) η-(lineJumpCoord m ρ hρ hρ1 p G e.2 e.1) η
  rw [h1,h2,h3]
  cases m <;> simp only [lineJumpRaw,Bool.false_eq_true,if_false,if_true,Submodule.coe_sub,Pi.sub_apply] <;> ring
#print axioms lineJumpVector_normSq
#print axioms lineJumpVector_sub
end
end ASEP1D
