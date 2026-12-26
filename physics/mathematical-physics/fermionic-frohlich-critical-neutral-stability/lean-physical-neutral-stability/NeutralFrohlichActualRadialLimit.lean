import NeutralFrohlichActualRadialDivergence

/-! Literal pointwise regularization limit off the single null
center. Both H and divergence converge to the physical singular
profiles, rather than an independently prescribed limit field. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators RealInnerProductSpace
namespace NeutralFrohlichGram

def radialEps (n:ℕ):ℝ:=1/((n:ℝ)+1)
lemma radial_eps_pos (n:ℕ):0<radialEps n:=by unfold radialEps;positivity
lemma radial_eps_tendsto : Tendsto radialEps atTop (𝓝 0):=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma regularized_inverse_tendsto (x:PhysSpace) (hx:x≠0) :
    Tendsto (fun n=>regularizedInverse (radialEps n) 0 x) atTop (𝓝 ((‖x‖^2)⁻¹)) := by
  have hn:(‖x‖^2)≠0:=pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h:= (radial_eps_tendsto.add_const (‖x‖^2)).inv₀ (by simpa using hn)
  simpa [regularizedInverse] using h

theorem regularized_radial_H_tendsto (χ:ℝ→ℝ) (l:Fin 3) (x:PhysSpace) (hx:x≠0) :
    Tendsto (fun n=>regularizedRadialH (radialEps n) χ l x) atTop (𝓝 (unitRadialH χ l x)) := by
  exact tendsto_const_nhds.mul (regularized_inverse_tendsto x hx)

theorem regularized_radial_div_tendsto (χ:ℝ→ℝ) (x:PhysSpace) (hx:x≠0) :
    Tendsto (fun n=>regularizedRadialDiv (radialEps n) χ x) atTop (𝓝 (unitRadialShort χ x)) := by
  let q:ℝ:=(‖x‖^2)⁻¹
  have hq:=regularized_inverse_tendsto x hx
  have qid:q*‖x‖^2=1:=inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hq2:q^2*‖x‖^2=q:=by calc
    _=q*(q*‖x‖^2):=by ring
    _=q:=by rw [qid,mul_one]
  have h : Tendsto (fun n=>regularizedRadialDiv (radialEps n) χ x) atTop
      (𝓝 (coulombPrefactor*(χ (‖x‖^2)*(3*q-2*q^2*‖x‖^2)+2*deriv χ (‖x‖^2)*q*‖x‖^2))) := by
    unfold regularizedRadialDiv
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul hq).sub (((hq.pow 2).const_mul 2).mul tendsto_const_nhds))).add
      ((tendsto_const_nhds.mul hq).mul tendsto_const_nhds))
  convert h using 1
  unfold unitRadialShort physicalCoulombField
  rw [sub_zero,←show q=(‖x‖^2)⁻¹ from rfl]
  congr 1
  have h2:2*q^2*‖x‖^2=2*q:=by rw [mul_assoc,hq2]
  rw [h2]
  have h1:2*deriv χ (‖x‖^2)*q*‖x‖^2=2*deriv χ (‖x‖^2):=by rw [mul_assoc,qid,mul_one]
  rw [h1]
  unfold coulombPrefactor
  ring

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.regularized_inverse_tendsto
#print axioms NeutralFrohlichGram.regularized_radial_H_tendsto
#print axioms NeutralFrohlichGram.regularized_radial_div_tendsto
