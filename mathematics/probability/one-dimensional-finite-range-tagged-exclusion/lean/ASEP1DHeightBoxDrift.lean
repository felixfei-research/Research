import ASEP1DHeightBoxLinearShift
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
def heightKernelSecondMoment (S:Finset ℤ) (p:ℤ→ℝ):ℝ:=∑z∈S,p z*(z.natAbs:ℝ)^2
def heightCharacteristic (S:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ):ℝ:=(1-2*ρ)*meanJump S p
theorem heightBox_alignedLinearError (N:ℕ) (hN:0<N) (y:ℝ) (D S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (η:ℤ→Bool)
    (hD:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆D)
    (hD':∀z∈S,Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆D.map (heightShiftEmbedding z)):
    |(∑z∈S,p z*(z:ℝ)*(∑u∈D,heightBoxWeight N y u*labCenteredOcc ρ η (u+z)))-
      meanJump S p*(∑u∈D,heightBoxWeight N y u*labCenteredOcc ρ η u)|≤2*heightKernelSecondMoment S p/N := by
  let L:=∑u∈D,heightBoxWeight N y u*labCenteredOcc ρ η u
  unfold meanJump heightKernelSecondMoment
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑z∈S,|p z*(z:ℝ)*(∑u∈D,heightBoxWeight N y u*labCenteredOcc ρ η (u+z))-(z:ℝ)*p z*L|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑z∈S,2*(p z*(z.natAbs:ℝ)^2)/N:=by
      apply Finset.sum_le_sum
      intro z hz
      have h:=heightBox_weightedShift N hN y D z (labCenteredOcc ρ η) (labCenteredOcc_bound ρ hρ hρ1 η) hD (hD' z hz)
      have e: p z*(z:ℝ)*(∑u∈D,heightBoxWeight N y u*labCenteredOcc ρ η (u+z))-(z:ℝ)*p z*L =
        p z*(z:ℝ)*((∑u∈D,heightBoxWeight N y u*labCenteredOcc ρ η (u+z))-L):=by ring
      rw [e,abs_mul,abs_mul,abs_of_nonneg (hp z)]
      have hzabs:|(z:ℝ)|=(z.natAbs:ℝ):=by cases z with | ofNat n => simp | negSucc n => simp; rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) n])]; ring
      rw [hzabs]
      have H:=mul_le_mul_of_nonneg_left h (mul_nonneg (hp z) (by positivity:(0:ℝ)≤z.natAbs))
      convert H using 1 <;> ring
    _ = _:=by rw [←Finset.sum_div,←Finset.mul_sum]
#print axioms heightBox_alignedLinearError
end
end ASEP1D
