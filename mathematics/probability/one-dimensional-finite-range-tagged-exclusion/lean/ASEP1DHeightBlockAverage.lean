import ASEP1DHeightBlockCentered
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def heightMovingBlockAverage (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (N ell:ℕ) (y c:ℝ) (T:NNReal) (t:NNReal):LineCylinderSpace:=
  labWeightedBlockAverage ρ hρ hρ1 (heightAffineClipBox N y c T) (heightBlock ell) (heightBoxWeight N (heightAffineClip y c T t))
theorem heightMovingBlockAverage_apply (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (N ell:ℕ) (y c:ℝ) (T t:NNReal) (η:ℤ→Bool):
    (heightMovingBlockAverage ρ hρ hρ1 N ell y c T t).1 η=
      ∑k∈heightAffineClipBox N y c T,heightBoxWeight N (heightAffineClip y c T t) k*(labBlockAverageCylinder ρ hρ hρ1 (heightBlock ell k)).1 η:=by
  unfold heightMovingBlockAverage labWeightedBlockAverage
  simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
theorem heightMovingBlockAverage_measurable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (N ell:ℕ) (y c:ℝ) (T:NNReal):
    Measurable (fun q:ℝ×(ℤ→Bool)=>(heightMovingBlockAverage ρ hρ hρ1 N ell y c T q.1.toNNReal).1 q.2):=by
  simp_rw [heightMovingBlockAverage_apply]
  apply Finset.measurable_sum
  intro k hk
  exact ((heightMovingBoxWeight_measurable N y c T k).comp measurable_fst).mul
    ((labBlockAverageCylinder ρ hρ hρ1 (heightBlock ell k)).2.1.comp measurable_snd)
theorem heightMovingBlockAverage_bound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (N ell:ℕ) (y c:ℝ) (T:NNReal):
    ∃C:ℝ,∀t η,|(heightMovingBlockAverage ρ hρ hρ1 N ell y c T t).1 η|≤C:=by
  let V:=heightAffineClipBox N y c T
  choose J hJ using (fun k:ℤ=>(labBlockAverageCylinder ρ hρ hρ1 (heightBlock ell k)).2.2.1)
  refine ⟨∑k∈V,J k/(N:ℝ),?_⟩
  intro t η
  rw [heightMovingBlockAverage_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [abs_mul,abs_of_nonneg (heightBoxWeight_nonneg N _ _)]
  have hk0:0≤J k:=(abs_nonneg _).trans (hJ k η)
  have H:=mul_le_mul (heightBoxWeight_le N (heightAffineClip y c T t) k) (hJ k η) (abs_nonneg _) (by positivity:(0:ℝ)≤1/N)
  convert H using 1 <;> ring
theorem heightMovingBlockAverage_envelope (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (N ell:ℕ) (hN:0<N) (hell:0<ell) (y c:ℝ) (T:NNReal):
    let G:=fun (v:ℝ) (η:ℤ→Bool)=>(heightMovingBlockAverage ρ hρ hρ1 N ell y c T v.toNNReal).1 η
    let E:=fun a=>(T:ℝ)*(∫v in 0..(T:ℝ),G v (actualLabOccupation S a v.toNNReal)^2)
    (∀a (t:NNReal),t≤T→(∫v in 0..(t:ℝ),G v (actualLabOccupation S a v.toNNReal))^2≤E a) ∧
      ρ*(∫a,E a∂pathLaw S ρ hρ hρ1 p hp)≤(T:ℝ)^2*(2*(ρ*(1-ρ))^2/((2*(ell:ℝ)+1)*(2*(ell:ℝ)))*(4*(ell:ℝ)+1))/N:=by
  dsimp only
  obtain ⟨C,hC⟩:=heightMovingBlockAverage_bound ρ hρ hρ1 N ell y c T
  have H:=particleLab_movingWeightedBlockAverage S hS hSym ρ hρ hρ1 p hp hpos T (heightAffineClipBox N y c T)
    (heightBlock ell) (fun v=>heightBoxWeight N (heightAffineClip y c T v.toNNReal)) (2*ell+1) (4*ell+1) (by omega)
    (fun x hx=>le_of_eq (heightBlock_card ell x).symm) (fun x hx=>heightBlock_overlap ell _ x)
    (fun v η=>(heightMovingBlockAverage ρ hρ hρ1 N ell y c T v.toNNReal).1 η) (fun v η=>rfl)
    (heightMovingBlockAverage_measurable ρ hρ hρ1 N ell y c T) C (1/(N:ℝ)) (fun v η=>hC _ η)
    (fun v=>heightMovingBoxWeight_squareMass N hN y c T v.toNNReal)
  refine ⟨H.1,?_⟩
  convert H.2 using 1 <;> push_cast <;> ring_nf
#print axioms heightMovingBlockAverage_envelope
end
end ASEP1D
