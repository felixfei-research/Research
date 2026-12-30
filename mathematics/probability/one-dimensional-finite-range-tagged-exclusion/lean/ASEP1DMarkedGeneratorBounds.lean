import ASEP1DActualPalmHilbertPullback
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem markedEnvGenerator_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (R L:ℤ) (hR:0≤R) (hL:0≤L)
    (F:(ℤ→Bool)→ℝ) (M:ℝ) (hM:∀η,|F η|≤M) (η:ℤ→Bool):
    |markedEnvGenerator S p R L F η|≤(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*M):=by
  unfold markedEnvGenerator
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑z∈S,p z*((2*((R+L:ℤ):ℝ)+1)*(2*M)):=by
      apply Finset.sum_le_sum;intro z hz
      rw [abs_mul,abs_of_nonneg (hp z)]
      apply mul_le_mul_of_nonneg_left _ (hp z)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _≤∑u∈Finset.Icc (-(R+L)) (R+L),2*M:=Finset.sum_le_sum fun u _=>(abs_sub _ _).trans (by linarith [hM (markedArrowUpdate u z η),hM η])
        _=_:=by
          rw [Finset.sum_const,nsmul_eq_mul,Int.card_Icc]
          have hh:0≤R+L+1- -(R+L):=by omega
          rw [show R+L+1- -(R+L)=2*(R+L)+1 by ring]
          have H:((2*(R+L)+1).toNat:ℤ)=2*(R+L)+1:=Int.toNat_of_nonneg (by omega)
          rw [←Int.cast_natCast, H]
          push_cast;ring
    _=_:=by rw [←Finset.sum_mul];ring
theorem markedEnvGenerator_measurable (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (markedEnvGenerator S p R L F):=by
  unfold markedEnvGenerator
  apply Finset.measurable_sum;intro z hz
  apply Measurable.const_mul
  apply Finset.measurable_sum;intro u hu
  exact (hF.comp (markedArrowUpdate_measurable u z)).sub hF
#print axioms markedEnvGenerator_bound
#print axioms markedEnvGenerator_measurable
end
end ASEP1D
