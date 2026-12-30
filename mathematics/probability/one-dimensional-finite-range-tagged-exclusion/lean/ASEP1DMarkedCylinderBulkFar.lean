import ASEP1DMarkedPhysicalGeneratorEval
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem bulkUpdate_farPhysical (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hR:0≤R)
    (η:ℤ→Bool) (u z:ℤ) (hFar:R+|z| < |u|):
    F (bulkUpdate z u η)=F η:=by
  apply hF
  intro x hx
  by_cases h0:x=0
  · simp [h0,palmOccupation]
  · unfold palmOccupation
    rw [if_neg h0,if_neg h0]
    unfold bulkUpdate
    split_ifs with H
    · have he:bulkGate z u η=true:=H
      unfold bulkGate at he
      split_ifs at he with hOut
      have hu:u≠0:=by omega
      have hv:u+z≠0:=by omega
      have hxa:x≠u:=by intro h;rw [h] at hx;have HZ:=abs_nonneg z;omega
      have hxb:x≠u+z:=by
        intro h
        have H':|u|≤|u+z|+|z|:=by
          have H0:=abs_sub (u+z) z
          simpa only [add_sub_cancel_right] using H0
        rw [h] at hx
        omega
      have ha:squeeze x≠squeeze u:=by intro h;apply hxa;have HH:=congrArg unsqueeze h;simpa only [unsqueeze_squeeze x h0,unsqueeze_squeeze u hu] using HH
      have hb:squeeze x≠squeeze (u+z):=by intro h;apply hxb;have HH:=congrArg unsqueeze h;simpa only [unsqueeze_squeeze x h0,unsqueeze_squeeze (u+z) hv] using HH
      rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    · rfl
theorem lineCylinder_bulkGenerator_sum (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (R L:ℤ) (hR:0≤R) (hL:0≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (z:ℤ) (hz:|z|≤L) (η:Site→Bool):
    (∑'x:Site,actualPalmBulkPhysicalSiteIncrement ρ (Real.sqrt (ρ*(1-ρ))) (lineCylinderWindow R) (lineSite z) x (lineCylinderCoeff ρ R F) η)=
      ((∑u∈Finset.Icc (-(R+L)) (R+L),(F (bulkUpdate z u (lineConfig η))-F (lineConfig η))):ℂ):=by
  let T:=Finset.Icc (-(R+L)) (R+L)
  rw [tsum_eq_sum (s:=T.map lineEmbedding)]
  · rw [Finset.sum_map]
    push_cast
    apply Finset.sum_congr rfl
    intro u hu
    simpa only [Complex.ofReal_sub] using lineCylinder_bulkIncrement_eq ρ hρ hρ1 R F hF u z η
  · intro x hx
    rcases x with ⟨u,v⟩
    by_cases hv:v=0
    · subst v
      change lineSite u∉T.map lineEmbedding at hx
      change actualPalmBulkPhysicalSiteIncrement ρ (Real.sqrt (ρ*(1-ρ))) (lineCylinderWindow R) (lineSite z) (lineSite u) (lineCylinderCoeff ρ R F) η=0
      rw [lineCylinder_bulkIncrement_eq ρ hρ hρ1 R F hF]
      have hu:u∉T:=fun H=>hx (Finset.mem_map.mpr ⟨u,H,rfl⟩)
      have hU:R+L < |u|:=by unfold T at hu;rw [Finset.mem_Icc,←abs_le] at hu;omega
      rw [bulkUpdate_farPhysical R F hF hR (lineConfig η) u z (by omega),sub_self]
      norm_num
    · exact lineCylinder_bulkIncrement_offline ρ hρ hρ1 R F hF u v z hv η
#print axioms bulkUpdate_farPhysical
#print axioms lineCylinder_bulkGenerator_sum
end
end ASEP1D
