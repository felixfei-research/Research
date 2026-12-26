import LondonActualIonicCoreAdmissible
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]
variable {I:Type*} [Fintype I] [DecidableEq I]

def londonComplexSiteSlope (F:(S→E)→ℂ)(x:S→E)(i:S)(v:E):ℂ:=
  deriv (fun t:ℝ=>F (londonSiteLine x i v t)) 0

def londonComplexOneBodyDensity (b:I→E)(F:(S→E)→ℂ)(x:S→E):ℝ:=
  (1/2:ℝ)*(∑i:S,((∑j:I,‖londonComplexSiteSlope F x i (b j)‖^2)+(1-2*‖x i‖⁻¹)*‖F x‖^2))

def londonSpinfulShiftOneBody (b:I→E)(Ψ:(S→E)→(S→Fin 2)→ℂ):ℝ:=
  ∑s:S→Fin 2,∫x:S→E,londonComplexOneBodyDensity b (fun y=>Ψ y s) x ∂Measure.pi (fun _:S=>μ)

def londonSpinfulMass (Ψ:(S→E)→(S→Fin 2)→ℂ):ℝ:=
  ∑s:S→Fin 2,∫x:S→E,‖Ψ x s‖^2 ∂Measure.pi (fun _:S=>μ)

lemma london_complex_norm_sq_real_imag (z:ℂ):‖z‖^2=z.re^2+z.im^2:=by rw [Complex.sq_norm,Complex.normSq_apply];ring

lemma london_complex_site_slope_split (F:(S→E)→ℂ)(hF:ContDiff ℝ 1 F)(x:S→E)(i:S)(v:E):
    londonSiteSlope (fun y=> (F y).re) x i v=(londonComplexSiteSlope F x i v).re ∧
    londonSiteSlope (fun y=> (F y).im) x i v=(londonComplexSiteSlope F x i v).im:=by
  let a:=fun t:ℝ=>londonSiteLine x i v t
  have hA:HasDerivAt a (Pi.single i v:S→E) 0:=by
    unfold a
    simp_rw [london_site_line_eq_add_single]
    simpa only [one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i v:S→E)).const_add x)
  have hFa:HasFDerivAt F (fderiv ℝ F (a 0)) (a 0):=((hF.differentiable le_rfl) (a 0)).hasFDerivAt
  have hD:HasDerivAt (F ∘ a) (fderiv ℝ F (a 0) (Pi.single i v)) 0:=hFa.comp_hasDerivAt 0 hA
  have hRe:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hD
  have hIm:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hD
  have hDer:londonComplexSiteSlope F x i v=fderiv ℝ F (a 0) (Pi.single i v):=hD.deriv
  rw [hDer]
  exact ⟨hRe.deriv,hIm.deriv⟩

lemma london_complex_onebody_split (b:I→E)(F:(S→E)→ℂ)(hF:ContDiff ℝ 1 F)(x:S→E):
    londonComplexOneBodyDensity b F x=
      londonOneBodyBilinearDensity b (fun y=>(F y).re) (fun y=>(F y).re) x+
      londonOneBodyBilinearDensity b (fun y=>(F y).im) (fun y=>(F y).im) x:=by
  unfold londonComplexOneBodyDensity londonOneBodyBilinearDensity
  rw [←mul_add,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hSl(j:I):‖londonComplexSiteSlope F x i (b j)‖^2=
      londonSiteSlope (fun y=>(F y).re) x i (b j)*londonSiteSlope (fun y=>(F y).re) x i (b j)+
      londonSiteSlope (fun y=>(F y).im) x i (b j)*londonSiteSlope (fun y=>(F y).im) x i (b j):=by
    rw [london_complex_norm_sq_real_imag,(london_complex_site_slope_split F hF x i (b j)).1,
      (london_complex_site_slope_split F hF x i (b j)).2]
    ring
  simp_rw [hSl,Finset.sum_add_distrib,london_complex_norm_sq_real_imag]
  ring

/-- Uniform ionic shifted one-body lower bound for the actual complex
spinful physical compact core, with literal spin sum, true complex
derivatives and full simultaneous position-spin exchange antisymmetry.
No fixed total-spin representation enters, so the same γ serves each. -/
theorem actual_london_spinful_atomic_pauli_gap_uniform (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃γ:ℝ,0<γ ∧ ∀n:ℕ,∀Ψ:(Fin n→E)→(Fin n→Fin 2)→ℂ,
      (∀s:Fin n→Fin 2,ContDiff ℝ 1 (fun x=>Ψ x s))→∀T:ℝ,0<T→
      (∀x:Fin n→E,∀i:Fin n,∀s:Fin n→Fin 2,T≤‖x i‖→Ψ x s=0)→
      (∀i j:Fin n,i≠j→∀(x:Fin n→E)(s:Fin n→Fin 2),
        Ψ (fun k=>x (Equiv.swap i j k)) (fun k=>s (Equiv.swap i j k))= -Ψ x s)→
      γ*((n:ℝ)-2)*londonSpinfulMass μ Ψ≤londonSpinfulShiftOneBody μ b Ψ:=by
  obtain ⟨γ,hγ,hGap⟩:=actual_london_manybody_pauli_atomic_gap_uniform μ hDim b
  refine ⟨γ,hγ,?_⟩
  intro n Ψ hΨ T hT hSupp hAnti
  let ν:=Measure.pi (fun _:Fin n=>μ)
  have hOne(s:Fin n→Fin 2):γ*((n:ℝ)-2)*(∫x:Fin n→E,‖Ψ x s‖^2 ∂ν)≤
      ∫x:Fin n→E,londonComplexOneBodyDensity b (fun y=>Ψ y s) x ∂ν:=by
    let f:=fun x:Fin n→E=>(Ψ x s).re
    let g:=fun x:Fin n→E=>(Ψ x s).im
    have hf:ContDiff ℝ 1 f:=Complex.reCLM.contDiff.comp (hΨ s)
    have hg:ContDiff ℝ 1 g:=Complex.imCLM.contDiff.comp (hΨ s)
    have hfS:∀x:Fin n→E,∀i:Fin n,T≤‖x i‖→f x=0:=by intro x i hx;simp [f,hSupp x i s hx]
    have hgS:∀x:Fin n→E,∀i:Fin n,T≤‖x i‖→g x=0:=by intro x i hx;simp [g,hSupp x i s hx]
    have hfA:=actual_london_ionic_compact_core_admissible μ hDim b f hf hT.le hfS
    have hgA:=actual_london_ionic_compact_core_admissible μ hDim b g hg hT.le hgS
    have hSA(i j:Fin n)(hij:i≠j)(hs:s i=s j):∀x:Fin n→E,Ψ (fun k=>x (Equiv.swap i j k)) s= -Ψ x s:=by
      intro x
      have H:(fun k:Fin n=>s (Equiv.swap i j k))=s:=by
        funext k
        by_cases hi:k=i
        · subst k;simpa using hs.symm
        · by_cases hj:k=j
          · subst k;simpa using hs
          · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
      have h:=hAnti i j hij x s
      rw [H] at h
      exact h
    have hfAnti(i j:Fin n)(hij:i≠j)(hs:s i=s j)(x:Fin n→E):f (fun k=>x (Equiv.swap i j k))= -f x:=by
      unfold f;rw [hSA i j hij hs x,Complex.neg_re]
    have hgAnti(i j:Fin n)(hij:i≠j)(hs:s i=s j)(x:Fin n→E):g (fun k=>x (Equiv.swap i j k))= -g x:=by
      unfold g;rw [hSA i j hij hs x,Complex.neg_im]
    have Hf:=hGap n f hf hfA T hT hfS s hfAnti
    have Hg:=hGap n g hg hgA T hT hgS s hgAnti
    have hMass:(∫x:Fin n→E,‖Ψ x s‖^2 ∂ν)=(∫x:Fin n→E,(f x)^2 ∂ν)+(∫x:Fin n→E,(g x)^2 ∂ν):=by
      simp_rw [london_complex_norm_sq_real_imag]
      exact integral_add hfA.1.integrable_sq hgA.1.integrable_sq
    have hEf:=actual_london_bilinear_integrability_of_admissible μ b f f hfA hfA
    have hEg:=actual_london_bilinear_integrability_of_admissible μ b g g hgA hgA
    have hEnergy:(∫x:Fin n→E,londonComplexOneBodyDensity b (fun y=>Ψ y s) x ∂ν)=londonOneBodyForm μ b f+londonOneBodyForm μ b g:=by
      simp_rw [london_complex_onebody_split b _ (hΨ s)]
      exact integral_add hEf hEg
    rw [hMass,hEnergy]
    linarith only [Hf,Hg]
  have H:=Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin n→Fin 2))) (fun s _=>hOne s)
  rw [←Finset.mul_sum] at H
  exact H

#print axioms actual_london_spinful_atomic_pauli_gap_uniform
end
end LondonLower
