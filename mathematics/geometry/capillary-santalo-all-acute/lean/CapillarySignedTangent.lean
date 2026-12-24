import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

open Real
noncomputable section
namespace CapillarySigned

def M (q X Z : ℝ) : ℝ := Real.sqrt (Z*(Z+q*X))
def W (c q X Z : ℝ) : ℝ :=
  ((1+c^2)*Z+q*X+2*c*M q X Z)/(2*q^2)
def WX (c q X Z : ℝ) : ℝ := (q + c*q*Z/M q X Z)/(2*q^2)
def WZ (c q X Z : ℝ) : ℝ :=
  (1+c^2+c*(2*Z+q*X)/M q X Z)/(2*q^2)
def tangent (c q X Z Q T : ℝ) : ℝ :=
  2*Q*WX c q X Z + 2*T*WZ c q X Z

theorem M_pos (q X Z : ℝ) (hq : 0<q) (hX : 0≤X) (hZ : 0<Z) :
    0<M q X Z := by unfold M; positivity

theorem explicit_WX_derivative (c q X Z : ℝ) (hq : 0<q) (hX : 0<X) (hZ : 0<Z) :
    HasDerivAt (fun x => W c q x Z) (WX c q X Z) X := by
  have hInner : HasDerivAt (fun x : ℝ => Z*(Z+q*x)) (Z*q) X := by
    simpa using ((hasDerivAt_const X Z).add ((hasDerivAt_id X).const_mul q)).const_mul Z
  have hs : HasDerivAt (fun x => Real.sqrt (Z*(Z+q*x))) ((Z*q)/(2*M q X Z)) X := by
    have hr := (Real.hasDerivAt_sqrt (x:=Z*(Z+q*X)) (by positivity : Z*(Z+q*X) ≠ 0)).comp X hInner
    convert hr using 1
    unfold M
    ring
  unfold W WX
  have h := (((hasDerivAt_const X ((1+c^2)*Z)).add ((hasDerivAt_id X).const_mul q)).add
    (hs.const_mul (2*c))).div_const (2*q^2)
  convert h using 1
  have hm := M_pos q X Z hq hX.le hZ
  field_simp [hq.ne',hm.ne']
  ring

theorem explicit_WZ_derivative (c q X Z : ℝ) (hq : 0<q) (hX : 0<X) (hZ : 0<Z) :
    HasDerivAt (fun z => W c q X z) (WZ c q X Z) Z := by
  have hInner : HasDerivAt (fun z : ℝ => z*(z+q*X)) (2*Z+q*X) Z := by
    convert (hasDerivAt_id Z).mul ((hasDerivAt_id Z).add_const (q*X)) using 1 <;> simp only [id_eq] <;> ring
  have hs : HasDerivAt (fun z => Real.sqrt (z*(z+q*X))) ((2*Z+q*X)/(2*M q X Z)) Z := by
    have hr := (Real.hasDerivAt_sqrt (x:=Z*(Z+q*X)) (by positivity : Z*(Z+q*X) ≠ 0)).comp Z hInner
    convert hr using 1
    unfold M
    ring
  unfold W WZ
  have h := ((((hasDerivAt_id Z).const_mul (1+c^2)).add_const (q*X)).add
    (hs.const_mul (2*c))).div_const (2*q^2)
  convert h using 1
  have hm := M_pos q X Z hq hX.le hZ
  field_simp [hq.ne',hm.ne']
  try ring

/-- Equality of the geometric-mean tangent occurs precisely on the
same positive ray; includes the exact signed horizontal Q. -/
theorem geometric_tangent (q X Z Q T : ℝ)
    (hq : 0<q) (hX : 0<X) (hZ : 0<Z) (hQ : 0<Q) (hT : 0<T) :
    2*M q X Z*M q Q T≤q*Q*Z+T*(2*Z+q*X) ∧
    (2*M q X Z*M q Q T=q*Q*Z+T*(2*Z+q*X) ↔ Q*Z=X*T) := by
  let A := M q X Z
  let B := M q Q T
  let U := T*(Z+q*X)
  let V := Z*(T+q*Q)
  have hA : 0<A := M_pos q X Z hq hX.le hZ
  have hB : 0<B := M_pos q Q T hq hQ.le hT
  have hU : 0<U := by unfold U; positivity
  have hV : 0<V := by unfold V; positivity
  have hA2 : A^2=Z*(Z+q*X) := Real.sq_sqrt (by positivity)
  have hB2 : B^2=T*(T+q*Q) := Real.sq_sqrt (by positivity)
  have hp : A^2*B^2=U*V := by rw [hA2,hB2]; unfold U V; ring
  have heq : (U+V)^2-(2*A*B)^2=(U-V)^2 := by
    calc
      _ = (U-V)^2+4*(U*V-A^2*B^2) := by ring
      _ = _ := by rw [hp,sub_self,mul_zero,add_zero]
  have hle : 2*A*B≤U+V := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [heq,sq_nonneg (U-V)]
  have heiff : (2*A*B=U+V) ↔ U=V := by
    constructor
    · intro h
      rw [h,sub_self] at heq
      nlinarith only [heq]
    · intro hUV
      have hh : (2*A*B)^2=(U+V)^2 := by
        rw [hUV,sub_self,zero_pow (by norm_num)] at heq
        rw [hUV]
        nlinarith only [heq]
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hh
  have hsum : U+V=q*Q*Z+T*(2*Z+q*X) := by unfold U V; ring
  have hdif : U-V=q*(X*T-Q*Z) := by unfold U V; ring
  rw [hsum] at hle heiff
  constructor
  · exact hle
  · rw [heiff]
    constructor
    · intro h
      have hz : 0=q*(X*T-Q*Z) := by rw [h,sub_self] at hdif; exact hdif
      have hz' := (mul_eq_zero.mp hz.symm).resolve_left hq.ne'
      linarith
    · intro h
      rw [h,sub_self,mul_zero] at hdif
      linarith

theorem actual_signed_tangent (c q X Z Q T : ℝ)
    (hc : 0<c) (hq : 0<q) (hX : 0<X) (hZ : 0<Z) (hQ : 0<Q) (hT : 0<T) :
    2*W c q Q T≤tangent c q X Z Q T ∧
    (tangent c q X Z Q T=2*W c q Q T ↔ Q*Z=X*T) := by
  let D := q*Q*Z+T*(2*Z+q*X)-2*M q X Z*M q Q T
  have hG := geometric_tangent q X Z Q T hq hX hZ hQ hT
  have hm := M_pos q X Z hq hX.le hZ
  have hD : 0≤D := sub_nonneg.mpr hG.1
  have hd : tangent c q X Z Q T - 2*W c q Q T = c*D/(q^2*M q X Z) := by
    unfold tangent WX WZ W D
    field_simp [hq.ne',hm.ne']
    ring
  constructor
  · exact sub_nonneg.mp (hd.symm ▸ (by positivity : 0≤c*D/(q^2*M q X Z)))
  · constructor
    · intro he
      rw [he,sub_self] at hd
      have hz : c*D=0 := (div_eq_zero_iff.mp hd.symm).resolve_right (by positivity : q^2*M q X Z≠0)
      have hD0 := (mul_eq_zero.mp hz).resolve_left hc.ne'
      unfold D at hD0
      exact hG.2.mp (by linarith)
    · intro hr
      have hD0 : D=0 := by unfold D; rw [hG.2.mpr hr,sub_self]
      rw [hD0,mul_zero,zero_div] at hd
      linarith

#print axioms explicit_WX_derivative
#print axioms explicit_WZ_derivative
#print axioms geometric_tangent
#print axioms actual_signed_tangent
end CapillarySigned
