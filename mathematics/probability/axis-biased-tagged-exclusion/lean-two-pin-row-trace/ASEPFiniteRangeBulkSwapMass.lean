import ASEPFiniteRangeImageSwapPathEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeBulkSwapMassTerm (f:GlobalCloudL2) (z x:Site):ℝ≥0∞:=
  if x≠0∧x+z≠0 then ENNReal.ofReal (asepFiniteRangePhysicalSwapNorm f x (x+z)^2) else 0

def asepFiniteRangeBulkSwapDirectionMass (f:GlobalCloudL2) (z:Site):ℝ≥0∞:=
  ∑'x:Site,asepFiniteRangeBulkSwapMassTerm f z x

def asepFiniteRangeBulkSwapSupportMass (A:Set Site) (f:GlobalCloudL2):ℝ≥0∞:=
  ∑'z:Site,if z∈A then asepFiniteRangeBulkSwapDirectionMass f z else 0

theorem asepFiniteRangeBulkSwapDirectionLeSupport (A:Set Site) (f:GlobalCloudL2) (z:Site) (hz:z∈A):
    asepFiniteRangeBulkSwapDirectionMass f z≤asepFiniteRangeBulkSwapSupportMass A f:=by
  have H:=ENNReal.le_tsum (f:=fun z:Site=>if z∈A then asepFiniteRangeBulkSwapDirectionMass f z else 0) z
  simpa [hz,asepFiniteRangeBulkSwapSupportMass] using H

theorem asepFiniteRangePuncturedSwapLeSupport (A:Set Site) {x y:Site}
    (h:asepFiniteRangePuncturedReach A x y):
    ∃C:ℝ,0≤C∧∀f,ENNReal.ofReal (asepFiniteRangePhysicalSwapNorm f x y^2)≤
      ENNReal.ofReal C*asepFiniteRangeBulkSwapSupportMass A f:=by
  obtain ⟨P,hP,C,hC,H⟩:=asepFiniteRangePhysicalSwapPathEnergy A h
  have hC0:0≤C:=by linarith only [hC]
  refine ⟨C*(P.card:ℝ),mul_nonneg hC0 (Nat.cast_nonneg _),fun f=>?_⟩
  have H0:=ENNReal.ofReal_le_ofReal (H f)
  rw [ENNReal.ofReal_mul hC0,ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)] at H0
  apply H0.trans
  rw [ENNReal.ofReal_mul hC0,ENNReal.ofReal_natCast,mul_assoc]
  apply mul_le_mul_left'
  have hE(e:Site×Site)(he:e∈P):ENNReal.ofReal (asepFiniteRangePhysicalSwapNorm f e.1 e.2^2)≤asepFiniteRangeBulkSwapSupportMass A f:=by
    have hq:=hP e he
    let z:=e.2-e.1
    have heq:e.1+z=e.2:=by dsimp [z];abel
    have H1:=ENNReal.le_tsum (f:=asepFiniteRangeBulkSwapMassTerm f z) e.1
    change asepFiniteRangeBulkSwapMassTerm f z e.1≤asepFiniteRangeBulkSwapDirectionMass f z at H1
    unfold asepFiniteRangeBulkSwapMassTerm at H1
    rw [heq,if_pos ⟨hq.1,hq.2.1⟩] at H1
    exact H1.trans (asepFiniteRangeBulkSwapDirectionLeSupport A f z hq.2.2)
  simpa [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (fun e he=>hE e he)

#print axioms asepFiniteRangePuncturedSwapLeSupport
end
end ASEPTwoPin
