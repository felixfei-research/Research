import IwaniecActualHodgeLpSharpAboveTwo
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Complex Real
open scoped ENNReal
namespace IwaniecMartin
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local instance : InnerProductSpace ℝ E:=InnerProductSpace.rclikeToReal ℂ E

def actualLpNormingVector (p:ℝ) (x:E) : E := (‖x‖^(p-2):ℝ) • x

theorem actual_Lp_norming_vector_norm (p:ℝ) (hp:1<p) (x:E) :
    ‖actualLpNormingVector p x‖=‖x‖^(p-1) := by
  by_cases hz:x=0
  · subst x; simp [actualLpNormingVector,Real.zero_rpow (by linarith : p-1≠0)]
  · have h:=norm_pos_iff.mpr hz
    rw [actualLpNormingVector,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg h.le _)]
    calc
      _=‖x‖^(p-2)*‖x‖^(1:ℝ) := by rw [Real.rpow_one]
      _=‖x‖^(p-1) := by rw [←Real.rpow_add h];congr 1 <;> ring

theorem actual_Lp_norming_vector_inner (p:ℝ) (hp:1<p) (x:E) :
    inner ℂ x (actualLpNormingVector p x) = (‖x‖^p:ℝ) := by
  by_cases hz:x=0
  · subst x; simp [actualLpNormingVector,Real.zero_rpow (by linarith : p≠0)]
  · have h:=norm_pos_iff.mpr hz
    rw [actualLpNormingVector,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,inner_self_eq_norm_sq_to_K]
    norm_cast
    rw [←Real.rpow_natCast ‖x‖ 2,←Real.rpow_add h]
    have he:p-2+(2:ℝ)=p := by ring
    norm_num only [Nat.cast_ofNat,he] <;> rfl

theorem actual_Lp_norming_vector_measurable [MeasurableSpace E] [BorelSpace E] (p:ℝ) :
    Measurable (actualLpNormingVector p (E:=E)) :=
  (measurable_norm.pow_const (p-2)).smul measurable_id

theorem actual_Lp_norming_vector_conjugate_power (p q:ℝ) (hpq:p.HolderConjugate q) (x:E) :
    ‖actualLpNormingVector p x‖^q=‖x‖^p := by
  rw [actual_Lp_norming_vector_norm p (Real.holderConjugate_iff.mp hpq).1,←Real.rpow_mul (norm_nonneg _),hpq.sub_one_mul_conj]

#print axioms IwaniecMartin.actual_Lp_norming_vector_norm
#print axioms IwaniecMartin.actual_Lp_norming_vector_inner
#print axioms IwaniecMartin.actual_Lp_norming_vector_measurable
#print axioms IwaniecMartin.actual_Lp_norming_vector_conjugate_power
end IwaniecMartin
