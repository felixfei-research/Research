import ASEP1DLinePairMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
def linePairTimeIntegral (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (h:LineL2 ρ hρ hρ1) (T:NNReal):
    LineL2 ρ hρ hρ1→L[ℝ]ℝ:=by
  let P:=linePairOperator m S hS ρ hρ hρ1 p hp hpos
  let I:LineL2 ρ hρ hρ1→ₗ[ℝ]ℝ:=
    {toFun:=fun f=>∫v in 0..(T:ℝ),inner ℝ h (P v.toNNReal f)
     map_add':=by
       intro f g
       simp_rw [map_add,inner_add_right]
       exact intervalIntegral.integral_add (linePairOperator_timeIntervalIntegrable m S hS ρ hρ hρ1 p hp hpos h f T) (linePairOperator_timeIntervalIntegrable m S hS ρ hρ hρ1 p hp hpos h g T)
     map_smul':=by
       intro r f
       simp_rw [map_smul,real_inner_smul_right]
       exact intervalIntegral.integral_const_mul r _}
  refine I.mkContinuous (‖h‖*(T:ℝ)) (fun f=>?_)
  change ‖∫v in 0..(T:ℝ),inner ℝ h (P v.toNNReal f)‖≤_
  have B:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(T:ℝ)) (C:=‖h‖*‖f‖) (f:=fun v=>inner ℝ h (P v.toNNReal f)) (fun v hv=>by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (linePairOperator_contract m S hS ρ hρ hρ1 p hp hpos v.toNNReal _) (norm_nonneg _)))
  rw [sub_zero,abs_of_nonneg (NNReal.coe_nonneg T)] at B
  convert B using 1 <;> ring
theorem linePairTimeIntegral_apply (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (h f:LineL2 ρ hρ hρ1) (T:NNReal):
    linePairTimeIntegral m S hS ρ hρ hρ1 p hp hpos h T f=∫v in 0..(T:ℝ),inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos v.toNNReal f):=rfl
theorem linePairOperator_closedDynkin (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (h u v:LineL2 ρ hρ hρ1) (hu:(u,v)∈(lineGeneratorGraph m S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure) (T:NNReal):
    inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos T u)-inner ℝ h u=
      ∫s in 0..(T:ℝ),inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos s.toNNReal v):=by
  let P:=linePairOperator m S hS ρ hρ hρ1 p hp hpos T
  let I:=linePairTimeIntegral m S hS ρ hρ hρ1 p hp hpos h T
  let C:Set (LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1):={a|inner ℝ h (P a.1)-inner ℝ h a.1=I a.2}
  have hC:IsClosed C:=isClosed_eq ((continuous_const.inner (P.continuous.comp continuous_fst)).sub (continuous_const.inner continuous_fst)) (I.continuous.comp continuous_snd)
  have H:(u,v)∈C:=closure_minimal (fun a ha=>by
    obtain ⟨F,rfl⟩:=ha
    exact linePairOperator_Dynkin m S hS ρ hρ hρ1 p hp hpos L hL hZ h F T) hC hu
  exact H
#print axioms linePairTimeIntegral_apply
#print axioms linePairOperator_closedDynkin
end
end ASEP1D
