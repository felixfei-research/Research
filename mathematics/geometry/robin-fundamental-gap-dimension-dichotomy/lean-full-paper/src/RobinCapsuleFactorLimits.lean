import RobinCapsuleLowerActual
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
set_option maxHeartbeats 1800000
theorem cap_lowerB_limit (β E:ℝ) {ε:ℕ→ℝ} (ht:Tendsto ε atTop (𝓝 0)):
    Tendsto (fun n=>capLowerB (ε n) β E) atTop (𝓝 E) := by
  have H:=(Real.continuous_exp.continuousAt.tendsto.comp (ht.mul_const β)).mul ((tendsto_const_nhds (x:=E)).add ((ht.const_mul 2).mul_const (β^3)))
  simpa [capLowerB] using H
theorem cap_lower_mass_factor_limit (C D β E:ℝ) (hD:0<D) {ε:ℕ→ℝ} (ht:Tendsto ε atTop (𝓝 0)):
    Tendsto (fun n=>capLowerMassFactor C (D/2-ε n) (ε n) (capLowerB (ε n) β E)) atTop (𝓝 1) := by
  have ha:0<D/2:=by positivity
  have hA:Tendsto (fun n=>D/2-ε n) atTop (𝓝 (D/2)):=by simpa using (tendsto_const_nhds (x:=D/2)).sub ht
  have hAi:=tendsto_const_nhds (x:=(1:ℝ)) |>.div hA ha.ne'
  have hS:=(ht.const_mul 2).mul (hAi.add (tendsto_const_nhds (x:=(1:ℝ))))
  have hE:=((ht.pow 2).const_mul C).add (ht.const_mul 2) |>.add ((ht.pow 2).const_mul 2)
  have H:=((tendsto_const_nhds (x:=(1:ℝ))).sub hS).sub (hE.mul (cap_lowerB_limit β E ht))
  simpa [capLowerMassFactor,capMassErr] using H
theorem cap_form_factor_limit (C D β:ℝ) (hD:0<D) {ε:ℕ→ℝ} (he:∀ n,0<ε n ∧ ε n<D/2) (ht:Tendsto ε atTop (𝓝 0)):
    Tendsto (fun n=>capFormFactor C (D/2-ε n) (ε n) β (sqrt (ε n))) atTop (𝓝 1) := by
  have ha:0<D/2:=by positivity
  have hA:Tendsto (fun n=>D/2-ε n) atTop (𝓝 (D/2)):=by simpa using (tendsto_const_nhds (x:=D/2)).sub ht
  have hAi:=tendsto_const_nhds (x:=(1:ℝ)) |>.div hA ha.ne'
  have hs:Tendsto (fun n=>sqrt (ε n)) atTop (𝓝 0):=by simpa using Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have hF:=((ht.mul hAi).add (tendsto_const_nhds (x:=(1:ℝ)))).const_mul C |>.add (tendsto_const_nhds (x:=(1:ℝ)))
  have H:=((tendsto_const_nhds (x:=(1:ℝ))).add hs).add (((((ht.add hs).mul ((hF.const_mul 2).add (tendsto_const_nhds (x:=(2:ℝ)))))).const_mul β))
  have H':Tendsto (fun n=>1+sqrt (ε n)+β*((ε n+sqrt (ε n))*(2*(C*(ε n/(D/2-ε n)+1)+1)+2))) atTop (𝓝 1):=by simpa [div_eq_mul_inv,one_div] using H
  apply H'.congr'
  exact Eventually.of_forall fun n=>by
    have hε:0<ε n:=(he n).1
    have hs0:0<sqrt (ε n):=sqrt_pos.2 hε
    have ha':0<D/2-ε n:=sub_pos.mpr (he n).2
    have hsq:=sq_sqrt hε.le
    have E1:(1/(D/2-ε n)+1/ε n)*C*(ε n)^2+ε n=(ε n)*(C*(ε n/(D/2-ε n)+1)+1):=by field_simp [hε.ne',ha'.ne']
    have E2:(1+1/sqrt (ε n))*ε n=ε n+sqrt (ε n):=by
      rw [add_mul,one_mul]
      have H:1/sqrt (ε n)*ε n=sqrt (ε n):=by
        calc
          _=1/sqrt (ε n)*(sqrt (ε n))^2:=by rw [hsq]
          _=_:=by field_simp [hs0.ne']
      rw [H]
    dsimp only
    unfold capFormFactor capSeamErr
    rw [E1]
    have E3:2*(ε n*(C*(ε n/(D/2-ε n)+1)+1))+2*ε n=ε n*(2*(C*(ε n/(D/2-ε n)+1)+1)+2):=by ring
    rw [E3]
    rw [show β*(1+1/sqrt (ε n))*(ε n*(2*(C*(ε n/(D/2-ε n)+1)+1)+2))=β*((1+1/sqrt (ε n))*ε n)*(2*(C*(ε n/(D/2-ε n)+1)+1)+2) by ring,E2]
    ring
#print axioms cap_lowerB_limit
#print axioms cap_lower_mass_factor_limit
#print axioms cap_form_factor_limit
end RobinFull
