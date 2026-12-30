import ASEPFiniteRangeMarkedTotalIncrementL4
import ASEPFiniteRangeMarkedWeightedCorrectedCylinderBracketIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000

theorem asepFiniteRangeMarkedSingleCountIncrementLeTotal (D:Finset Site) (a:ASEPFiniteRangeMarkedRealTimePath D) (s t:NNReal) (hst:s≤t) (i:{z:Site // z∈D}):
    (asepFiniteRangeMarkedCountRegularization D a t i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ)≤
      (asepFiniteRangeMarkedTotalIncrement D a s t:ℝ):=by
  let A:=asepFiniteRangeMarkedCountRegularization D a t
  let B:=asepFiniteRangeMarkedCountRegularization D a s
  have H:∀j,B j≤A j:=asepFiniteRangeMarkedCountRegularizationMono D a hst
  have Hsum:(∑j:{z:Site // z∈D},B j)≤∑j:{z:Site // z∈D},A j:=Finset.sum_le_sum fun j _=>H j
  have he:asepFiniteRangeMarkedTotalIncrement D a s t=∑j:{z:Site // z∈D},(A j-B j):=by
    unfold asepFiniteRangeMarkedTotalIncrement asepFiniteRangeMarkedTotalCount asepFiniteRangeMarkedJointRegularization
    change (∑j,A j)-(∑j,B j)=_
    exact (Finset.sum_tsub_distrib univ (fun j _=>H j)).symm
  change (A i:ℝ)-(B i:ℝ)≤_
  rw [he,←Nat.cast_sub (H i)]
  exact_mod_cast Finset.single_le_sum (fun j _=>Nat.zero_le (A j-B j)) (Finset.mem_univ i)

theorem asepFiniteRangeMarkedWeightedCorrectedUnitIncrementBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (s t:NNReal) (hst:s≤t) (hunit:t-s≤1):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      |asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g t a-asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g s a|≤
      (∑i:{z:Site // z∈D},|k i| *(1+p i))*(asepFiniteRangeMarkedTotalIncrement D a s t+1:ℝ)+
      2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖+‖asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)‖:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  have Hrate:∀ᵐa∂μ,∀i:{z:Site // z∈D},asepFiniteRangeMarkedAdaptedCumulativeRate D p i t a=asepFiniteRangeMarkedIntegratedRate D p i 0 t a∧
       asepFiniteRangeMarkedAdaptedCumulativeRate D p i s a=asepFiniteRangeMarkedIntegratedRate D p i 0 s a:=by
    rw [ae_all_iff]
    intro i
    exact (asepFiniteRangeMarkedAdaptedCumulativeRateExactAE D ρ hρ hρ1 p hp i t).and (asepFiniteRangeMarkedAdaptedCumulativeRateExactAE D ρ hρ hρ1 p hp i s)
  filter_upwards [Hrate,asepFiniteRangeMarkedEnvMartingaleIncrementAE D ρ hρ hρ1 p hp hpos V g] with a ha hb
  let M:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g
  let F:=asepFiniteRangeMarkedWeightedRawMartingale D p k
  let G:=asepFiniteRangeMarkedEnvMartingale D ρ p V g
  let L:ℝ:=asepFiniteRangeMarkedTotalIncrement D a s t
  have hL:0≤L:=by unfold L;positivity
  have hst':((t:ℝ)-(s:ℝ))≤1:=by rw [←NNReal.coe_sub hst];exact_mod_cast hunit
  have HG:|G t a-G s a|≤2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖+
      ‖asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)‖:=by
    have H:=asepFiniteRangeMarkedEnvDynkinIncrementBound D ρ p V g s (t-s) a
    have he:=hb s (t-s)
    rw [add_tsub_cancel_of_le hst] at he
    change |G t a-G s a|≤_
    rw [show G t a-G s a=_ from he]
    exact H.trans (add_le_add_left (by simpa using mul_le_mul_of_nonneg_right (show ((t-s:NNReal):ℝ)≤1 by exact_mod_cast hunit) (norm_nonneg (asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)))) _)
  have HF:|F t a-F s a|≤(∑i:{z:Site // z∈D},|k i| *(1+p i))*(L+1):=by
    unfold F asepFiniteRangeMarkedWeightedRawMartingale
    rw [←Finset.sum_sub_distrib,Finset.sum_mul]
    calc
      _≤∑i:{z:Site // z∈D},|k i*asepFiniteRangeMarkedCompensatedCount D p i t a-k i*asepFiniteRangeMarkedCompensatedCount D p i s a|:=abs_sum_le_sum_abs _ _
      _≤_:=by
        apply Finset.sum_le_sum
        intro i _
        rw [←mul_sub,abs_mul]
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        unfold asepFiniteRangeMarkedCompensatedCount
        rw [(ha i).1,(ha i).2]
        have hR:=asepFiniteRangeMarkedCumulativeRateIncrementBounds D p hp i a s t hst
        have hn:0≤(asepFiniteRangeMarkedCountRegularization D a t i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ):=sub_nonneg.mpr (by exact_mod_cast asepFiniteRangeMarkedCountRegularizationMono D a hst i)
        have he:((asepFiniteRangeMarkedCountRegularization D a t i:ℝ)-asepFiniteRangeMarkedIntegratedRate D p i 0 t a)-
          ((asepFiniteRangeMarkedCountRegularization D a s i:ℝ)-asepFiniteRangeMarkedIntegratedRate D p i 0 s a)=
          ((asepFiniteRangeMarkedCountRegularization D a t i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ))-
          (asepFiniteRangeMarkedIntegratedRate D p i 0 t a-asepFiniteRangeMarkedIntegratedRate D p i 0 s a):=by ring
        rw [he]
        apply (abs_sub _ _).trans
        rw [abs_of_nonneg hn,abs_of_nonneg hR.1]
        have Hn:=asepFiniteRangeMarkedSingleCountIncrementLeTotal D a s t hst i
        have hr:=hR.2.trans (by simpa using mul_le_mul_of_nonneg_right hst' (hp i))
        change _≤(1+p i)*(L+1)
        nlinarith [mul_nonneg hL (hp i)]
  change |M t a-M s a|≤_
  have he:M t a-M s a=(F t a-F s a)+(G t a-G s a):=by unfold M F G asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale;ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith [HF,HG])

#print axioms asepFiniteRangeMarkedSingleCountIncrementLeTotal
#print axioms asepFiniteRangeMarkedWeightedCorrectedUnitIncrementBound
end
end ASEPTwoPin
