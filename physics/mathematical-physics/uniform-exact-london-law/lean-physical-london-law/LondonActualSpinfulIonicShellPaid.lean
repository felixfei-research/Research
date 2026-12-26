import LondonActualSpinfulIonicSpectatorChemical
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T]
variable {I:Type*}[Fintype I][DecidableEq I]

def londonSpinfulAssignedIonicShell (W:E→ℝ)(Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ):ℝ:=
  ∑σ:(S⊕T)→Fin 2,∑i:S,∫q:(S⊕T)→E,W (q (Sum.inl i))*‖Ψ q σ‖^2 ∂londonManyMeasure μ (S⊕T)

/-- Actual shell correction, summed over local occupancy and all spin
components. No supplied local-energy or shell integral bound. -/
lemma actual_london_spinful_ionic_shell_bound (W:E→ℝ)(hW:Measurable W){d:ℝ}(hd:0≤d)(hBound:∀x,0≤W x ∧ W x≤d)
    (Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)
    (hΨ:∀σ,Continuous (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ)):
    0≤londonSpinfulAssignedIonicShell μ W Ψ ∧
    londonSpinfulAssignedIonicShell μ W Ψ≤d*(Fintype.card S:ℝ)*londonSpinfulMass μ Ψ:=by
  let ν:=londonManyMeasure μ (S⊕T)
  let m:=fun σ:(S⊕T)→Fin 2=>∫q:(S⊕T)→E,‖Ψ q σ‖^2 ∂ν
  let A:=fun σ i=>∫q:(S⊕T)→E,W (q (Sum.inl i))*‖Ψ q σ‖^2 ∂ν
  have hA0(σ:(S⊕T)→Fin 2)(i:S):0≤A σ i:=integral_nonneg (fun q=>mul_nonneg (hBound _).1 (sq_nonneg _))
  have hA(σ:(S⊕T)→Fin 2)(i:S):A σ i≤d*m σ:=by
    let F:=fun q=>Ψ q σ
    let f:=fun q=>(F q).re
    let g:=fun q=>(F q).im
    have hf:Continuous f:=Complex.continuous_re.comp (hΨ σ)
    have hg:Continuous g:=Complex.continuous_im.comp (hΨ σ)
    have hfS:HasCompactSupport f:=(hΨS σ).comp_left (g:=Complex.re) (by simp)
    have hgS:HasCompactSupport g:=(hΨS σ).comp_left (g:=Complex.im) (by simp)
    have hfL:MemLp f 2 ν:=hf.memLp_of_hasCompactSupport hfS
    have hgL:MemLp g 2 ν:=hg.memLp_of_hasCompactSupport hgS
    have hM:Integrable (fun q=>‖F q‖^2) ν:=by
      simp_rw [london_complex_norm_sq_real_imag]
      exact hfL.integrable_sq.add hgL.integrable_sq
    have hWI:Integrable (fun q=>W (q (Sum.inl i))*‖F q‖^2) ν:=by
      apply (hM.const_mul d).mono' ((hW.comp (measurable_pi_apply (Sum.inl i))).aestronglyMeasurable.mul hM.1)
      filter_upwards [] with q
      change |W (q (Sum.inl i))*‖F q‖^2|≤d*‖F q‖^2
      rw [abs_mul,abs_of_nonneg (hBound _).1,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hBound _).2 (sq_nonneg _)
    have H:=integral_mono hWI (hM.const_mul d) (fun q=>mul_le_mul_of_nonneg_right (hBound (q (Sum.inl i))).2 (sq_nonneg ‖F q‖))
    change A σ i≤∫q:(S⊕T)→E,d*‖F q‖^2 ∂ν at H
    rw [integral_const_mul] at H
    exact H
  have H:=Finset.sum_le_sum (s:=(Finset.univ:Finset ((S⊕T)→Fin 2))) (fun σ _=>Finset.sum_le_sum (s:=(Finset.univ:Finset S)) (fun i _=>hA σ i))
  simp_rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  change (∑σ:(S⊕T)→Fin 2,∑i:S,A σ i)≤∑σ:(S⊕T)→Fin 2,(Fintype.card S:ℝ)*(d*m σ) at H
  simp_rw [←mul_assoc,mul_comm (Fintype.card S:ℝ) d] at H
  rw [←Finset.mul_sum] at H
  exact ⟨Finset.sum_nonneg (fun σ _=>Finset.sum_nonneg (fun i _=>hA0 σ i)),H⟩

/-- True local ionic shifted energy after the actual IMS shell
subtraction. Uniform positive chemical and deficit coefficients come
from the verified two-electron and Pauli gaps. -/
theorem actual_london_spinful_ionic_shell_paid (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃θ c:ℝ,0<θ ∧ θ<1/2 ∧ 0<c ∧
    ∀(U V:Type v)[Fintype U][DecidableEq U][Fintype V][DecidableEq V],
    Fintype.card U≠1→∀Ψ:((U⊕V)→E)→((U⊕V)→Fin 2)→ℂ,
    (∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))→(∀σ,HasCompactSupport (fun q=>Ψ q σ))→
    (∀i j:U,i≠j→∀q σ,Ψ (fun k=>q (Equiv.swap (Sum.inl i) (Sum.inl j) k))
        (fun k=>σ (Equiv.swap (Sum.inl i) (Sum.inl j) k))= -Ψ q σ)→
    ∀W:E→ℝ,Measurable W→∀d:ℝ,0≤d→d≤c/8→(∀x,0≤W x ∧ W x≤d)→
    ∀e:ℝ,|e|≤c/4→
    (e+θ*((Fintype.card U:ℝ)-1)+(c/2)*|((Fintype.card U:ℝ)-1)|)*londonSpinfulMass μ Ψ≤
      londonSpinfulAssignedIonicOneBody μ b Ψ+londonSpinfulAssignedIonicHalfRepulsion μ Ψ-
      londonSpinfulAssignedIonicShell μ W Ψ:=by
  obtain ⟨θ,c,hθ,hθ1,hc,hG⟩:=actual_london_spinful_ionic_spectator_chemical μ hDim b
  refine ⟨θ,c,hθ,hθ1,hc,?_⟩
  intro U V _ _ _ _ hn Ψ hΨ hΨS hAnti W hW d hd hdc hBound e he
  let m:=londonSpinfulMass μ Ψ
  have hm:0≤m:=Finset.sum_nonneg (fun σ _=>integral_nonneg (fun _=>sq_nonneg _))
  have H:=hG U V hn Ψ hΨ hΨS hAnti
  have H1:=actual_london_ionic_shell_absorption hc hm hd hdc he (Fintype.card U) hn H
  have H2:=(actual_london_spinful_ionic_shell_bound μ W hW hd hBound Ψ (fun σ=>(hΨ σ).continuous) hΨS).2
  linarith only [H1,H2]
#print axioms actual_london_spinful_ionic_shell_bound
#print axioms actual_london_spinful_ionic_shell_paid
end
end LondonLower
