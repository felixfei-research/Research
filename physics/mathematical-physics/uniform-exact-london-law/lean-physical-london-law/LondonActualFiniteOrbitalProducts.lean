import LondonActualCutoffGroundDensity

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Exact physical product-measure factorization for arbitrary finite
number of sites, including zero, proved by genuine Fubini splitting. -/
theorem actual_london_integrable_fin_product (n:ℕ)(f:Fin n→E→ℝ)
    (hf:∀i,Integrable (f i) μ):
    Integrable (fun x:Fin n→E=>∏i,f i (x i)) (Measure.pi (fun _:Fin n=>μ)) ∧
    (∫x:Fin n→E,∏i,f i (x i) ∂Measure.pi (fun _:Fin n=>μ))=∏i,∫x:E,f i x ∂μ:=by
  induction n with
  | zero =>
      have hm:(Measure.pi (fun _:Fin 0=>μ)) univ=1:=by rw [Measure.pi_univ,Fin.prod_univ_zero]
      haveI:IsFiniteMeasure (Measure.pi (fun _:Fin 0=>μ)):=⟨by rw [hm]; norm_num⟩
      simp_rw [Fin.prod_univ_zero]
      refine ⟨integrable_const 1,?_⟩
      rw [integral_const,smul_eq_mul,mul_one]
      unfold Measure.real
      rw [hm,ENNReal.toReal_one]
  | succ n ih =>
      have hPrev:=ih (fun i=>f i.succ) (fun i=>hf i.succ)
      let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>E) 0
      let ν:=Measure.pi (fun _:Fin (n+1)=>μ)
      let ν':=Measure.pi (fun _:Fin n=>μ)
      have hp:MeasurePreserving e ν (μ.prod ν'):=measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>μ) 0
      let A:=fun p:E×(Fin n→E)=>f 0 p.1*(∏i,f i.succ (p.2 i))
      have hA:Integrable A (μ.prod ν'):=(hf 0).mul_prod hPrev.1
      have he:(fun x:Fin (n+1)→E=>∏i,f i (x i))=A ∘ e:=by
        funext x
        rw [Fin.prod_univ_succ]
        rfl
      constructor
      · rw [he]; exact hp.integrable_comp_of_integrable hA
      · rw [he]
        change (∫x:Fin (n+1)→E,A (e x) ∂ν)=_
        rw [hp.integral_comp' A]
        unfold A
        rw [integral_prod_mul (f 0) (fun z:Fin n→E=>∏i,f i.succ (z i)),hPrev.2,Fin.prod_univ_succ]

variable {S:Type*} [Fintype S] [DecidableEq S]

include μ in
/-- Exact product factorization on arbitrary finite atom labels, using
the physical product Haar measure, with no factorization input. -/
theorem actual_london_integrable_site_product (f:S→E→ℝ)
    (hf:∀i,Integrable (f i) μ):
    Integrable (fun x:S→E=>∏i,f i (x i)) (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,∏i,f i (x i) ∂Measure.pi (fun _:S=>μ))=∏i,∫x:E,f i x ∂μ:=by
  classical
  let eq:Fin (Fintype.card S)≃S:=(Fintype.equivFin S).symm
  let e:=MeasurableEquiv.piCongrLeft (fun _:S=>E) eq
  let P:=fun x:S→E=>∏i,f i (x i)
  let Q:=fun x:Fin (Fintype.card S)→E=>∏i,f (eq i) (x i)
  have hQ:=actual_london_integrable_fin_product μ (Fintype.card S) (fun i=>f (eq i)) (fun i=>hf (eq i))
  have hPres:MeasurePreserving e (Measure.pi (fun _:Fin (Fintype.card S)=>μ)) (Measure.pi (fun _:S=>μ)):=
    measurePreserving_piCongrLeft (fun _:S=>μ) eq
  have hEq:Q=P ∘ e:=by
    funext x
    unfold Q P
    change (∏i,f (eq i) (x i))=∏i,f i (e x i)
    exact Fintype.prod_equiv eq _ _ (by intro i; simp [e,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft])
  refine ⟨?_,?_⟩
  · change Integrable P _
    apply (hPres.integrable_comp_emb e.measurableEmbedding).mp
    change Integrable (P ∘ e) _
    rw [←hEq]
    exact hQ.1
  · change (∫x:S→E,P x ∂Measure.pi (fun _:S=>μ))=_
    rw [←hPres.integral_comp' P]
    change (∫x:Fin (Fintype.card S)→E,(P ∘ e) x ∂Measure.pi (fun _:Fin (Fintype.card S)=>μ))=_
    rw [←hEq,hQ.2]
    exact Fintype.prod_equiv eq _ _ (fun _=>rfl)

def londonGroundProduct (φ:S→E→ℝ)(x:S→E):ℝ:=∏i,φ i (x i)

include μ in
/-- Genuine product of normalised physical site wave functions has
unit square integral and belongs to L² of the actual N-site measure. -/
theorem actual_london_ground_product_norm (φ:S→E→ℝ)
    (hφ:∀i,MemLp (φ i) 2 μ)(hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1):
    MemLp (londonGroundProduct φ) 2 (Measure.pi (fun _:S=>μ)) ∧
      (∫x:S→E,(londonGroundProduct φ x)^2 ∂Measure.pi (fun _:S=>μ))=1:=by
  have H:=actual_london_integrable_site_product μ (fun i x=>(φ i x)^2) (fun i=>(hφ i).integrable_sq)
  have he:(fun x:S→E=>(londonGroundProduct φ x)^2)=fun x=>∏i,(φ i (x i))^2:=by
    funext x; unfold londonGroundProduct; rw [Finset.prod_pow]
  have hMeas:AEStronglyMeasurable (londonGroundProduct φ) (Measure.pi (fun _:S=>μ)):=by
    unfold londonGroundProduct
    have HI:∀i:S,AEStronglyMeasurable (fun x:S→E=>φ i (x i)) (Measure.pi (fun _:S=>μ)):=by
      intro i
      have hmp:QuasiMeasurePreserving (fun x:S→E=>x i) (Measure.pi (fun _:S=>μ)) μ:=
        quasiMeasurePreserving_eval (fun _:S=>μ) i
      exact (hφ i).1.comp_quasiMeasurePreserving hmp
    convert (Finset.aestronglyMeasurable_prod Finset.univ (fun i _=>HI i)) using 1
    funext x
    simp only [Finset.prod_apply]
  refine ⟨(memLp_two_iff_integrable_sq hMeas).2 (by rw [he]; exact H.1),?_⟩
  rw [he,H.2]
  simp [hNorm]

#print axioms actual_london_integrable_site_product
#print axioms actual_london_ground_product_norm
end
end LondonLower
