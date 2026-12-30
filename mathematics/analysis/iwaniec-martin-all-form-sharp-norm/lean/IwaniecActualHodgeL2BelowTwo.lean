import IwaniecActualHodgeDualPairing
import IwaniecActualLpDualCutoffLimit
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I

theorem actual_conjugate_power_bound (p q A M:ℝ) (hpq:p.HolderConjugate q)
    (hA:0≤A) (hM:0≤M) (h:A≤M*A^(1/q)) : A^(1/p)≤M := by
  have hp:0<p:=lt_trans zero_lt_one (Real.holderConjugate_iff.mp hpq).1
  by_cases hz:A=0
  · rw [hz,Real.zero_rpow (one_div_pos.mpr hp).ne']; exact hM
  · have hAp:0<A:=lt_of_le_of_ne hA (Ne.symm hz)
    have hE:A^(1/p)*A^(1/q)=A := by
      rw [←Real.rpow_add hAp]
      have hsum:1/p+1/q=1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
      rw [hsum,Real.rpow_one]
    exact (mul_le_mul_right (Real.rpow_pos_of_pos hAp _)).mp (hE.trans_le h)

theorem actual_Hodge_L2_memLp_below_bound (p q:ℝ)
    [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal p)] [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal q)]
    (hpq:p.HolderConjugate q) (hq:2<q) (f:V→W)
    (hf:MemLp f (ENNReal.ofReal p) volume) (hf2:MemLp f 2 volume) :
    ∃ h:MemLp (actualHodgeL2 (hf2.toLp f)) (ENNReal.ofReal p) volume,
       ‖h.toLp (actualHodgeL2 (hf2.toLp f))‖≤(q-1)*‖hf.toLp f‖ := by
  letI:MeasurableSpace W:=borel W
  letI:BorelSpace W:=⟨rfl⟩
  let u:V→W:=actualHodgeL2 (hf2.toLp f)
  let a:= (Lp.aestronglyMeasurable (actualHodgeL2 (hf2.toLp f))).mk u
  have hau:u=ᵐ[volume] a:=(Lp.aestronglyMeasurable (actualHodgeL2 (hf2.toLp f))).ae_eq_mk
  have haM:Measurable a:=(Lp.aestronglyMeasurable (actualHodgeL2 (hf2.toLp f))).stronglyMeasurable_mk.measurable
  have hp1:1<p:=(Real.holderConjugate_iff.mp hpq).1
  have hp:0<p:=lt_trans zero_lt_one hp1
  let M:ℝ:=(q-1)*‖hf.toLp f‖
  have hM:0≤M:=mul_nonneg (by linarith) (norm_nonneg _)
  have hB (j:ℕ):(∫ x,actualLpDualPower p a j x)^(1/p)≤M := by
    let g:=actualLpDualTest p a j
    let A:=∫ x,actualLpDualPower p a j x
    have hA:0≤A:=integral_nonneg (actual_Lp_dual_power_nonnegative p a j)
    have hgq:MemLp g (ENNReal.ofReal q) volume:=actual_Lp_dual_test_memLp a haM p hp1 j _
    have hg2:MemLp g 2 volume:=actual_Lp_dual_test_memLp a haM p hp1 j _
    have hT:=actual_Hodge_dual_test_bound f g p q hpq hq hf hf2 hgq hg2
    have hI:(∫ x:V,inner ℂ (u x) (g x))=(A:ℂ) := by
      rw [←integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [hau] with x hx
      rw [hx]
      exact actual_Lp_dual_test_inner p hp1 a j x
    change ‖∫ x:V,inner ℂ (u x) (g x)‖≤M*‖hgq.toLp g‖ at hT
    rw [hI,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA,actual_Lp_norm_eq_power_root volume q (by linarith) g hgq] at hT
    have hgpow:(∫ x,‖g x‖^q)=A := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact actual_Lp_dual_test_conjugate_power p q hpq a j x
    rw [hgpow] at hT
    exact actual_conjugate_power_bound p q A M hpq hA hM hT
  obtain ⟨ha,hbound⟩:=actual_Lp_from_cutoff_power_bound a haM p hp M hM hB
  have hu:MemLp u (ENNReal.ofReal p) volume:=(memLp_congr_ae hau).mpr ha
  refine ⟨hu,?_⟩
  rw [hu.toLp_congr ha hau]
  exact hbound

#print axioms IwaniecMartin.actual_conjugate_power_bound
#print axioms IwaniecMartin.actual_Hodge_L2_memLp_below_bound
end IwaniecMartin
