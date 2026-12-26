import LondonActualPairParityTrial
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]

include μ in
/-- Actual joint integral of arbitrary integrable two-site function
times independently integrable weights at all other sites. Allows
inserting a bounded measured observable at any site. -/
theorem actual_london_pair_integral_factor
    (f:S→E→ℝ)(hf:∀i,Integrable (f i) μ)
    (ψ:E→E→ℝ)(hψ:Integrable (fun p:E×E=>ψ p.1 p.2) (μ.prod μ))
    (i j:S)(hij:i≠j):
    Integrable (londonPairOrbitalProduct f ψ i j) (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,londonPairOrbitalProduct f ψ i j x ∂Measure.pi (fun _:S=>μ))=
      (∫p:E×E,ψ p.1 p.2 ∂μ.prod μ)*∏k∈(Finset.univ.erase i).erase j,∫z:E,f k z ∂μ:=by
  classical
  let U:Type _ := {k:S//k=i∨k=j}
  let V:Type _ := {k:S//¬(k=i∨k=j)}
  let ui:U:=⟨i,Or.inl rfl⟩
  let uj:U:=⟨j,Or.inr rfl⟩
  let eq:=londonTwoAtomLabelEquiv i j hij
  let e:=MeasurableEquiv.piCongrLeft (fun _:U=>E) eq
  let e2:=MeasurableEquiv.piFinTwo (fun _:Fin 2=>E)
  let ePair:=e.symm.trans e2
  let νU:=Measure.pi (fun _:U=>μ)
  let νV:=Measure.pi (fun _:V=>μ)
  let ν:=Measure.pi (fun _:S=>μ)
  let F:=fun x:U→E=>ψ (x ui) (x uj)
  let G:=londonGroundProduct (fun v:V=>f v.val)
  have hPres:MeasurePreserving e (Measure.pi (fun _:Fin 2=>μ)) νU:=
    measurePreserving_piCongrLeft (fun _:U=>μ) eq
  have hPres2:MeasurePreserving e2 (Measure.pi (fun _:Fin 2=>μ)) (μ.prod μ):=
    measurePreserving_piFinTwo (fun _:Fin 2=>μ)
  have hpPair:MeasurePreserving ePair νU (μ.prod μ):=
    hPres2.comp (MeasurePreserving.symm e hPres)
  have hE:∀x:U→E,ePair x=(x ui,x uj):=by
    intro x
    change e2 (e.symm x) = _
    rw [MeasurableEquiv.piFinTwo_apply]
    change ((e.symm x) 0,(e.symm x) 1) = _
    have h0:(e.symm x) 0=x ui:=by change x (eq 0)=_; rfl
    have h1:(e.symm x) 1=x uj:=by change x (eq 1)=_; rfl
    rw [h0,h1]
  have hFE:F=(fun p:E×E=>ψ p.1 p.2) ∘ ePair:=by funext x; simp [F,hE]
  have hFI:Integrable F νU:=by rw [hFE]; exact hpPair.integrable_comp_of_integrable hψ
  have hFN:(∫x,F x ∂νU)=(∫p:E×E,ψ p.1 p.2 ∂μ.prod μ):=by
    rw [hFE]
    change (∫x:U→E,(fun p:E×E=>ψ p.1 p.2) (ePair x) ∂νU)=_
    exact hpPair.integral_comp' (fun p:E×E=>ψ p.1 p.2)
  have hG:=actual_london_integrable_site_product μ (fun v:V=>f v.val) (fun v=>hf v.val)
  let split:=MeasurableEquiv.piEquivPiSubtypeProd (fun _:S=>E) (fun k=>k=i∨k=j)
  have hsplit:MeasurePreserving split ν (νU.prod νV):=
    measurePreserving_piEquivPiSubtypeProd (fun _:S=>μ) (fun k=>k=i∨k=j)
  let A:=fun p:(U→E)×(V→E)=>F p.1*G p.2
  have hAeq:londonPairOrbitalProduct f ψ i j=A ∘ split:=by
    funext x
    unfold londonPairOrbitalProduct A F G londonGroundProduct
    change _=ψ (x i) (x j)*(∏v:V,f v.val (x v.val))
    congr 1
    exact Finset.prod_subtype _ (by intro k; simp [Finset.mem_erase]; tauto) _
  have hA:Integrable A (νU.prod νV):=hFI.mul_prod hG.1
  refine ⟨?_,?_⟩
  · rw [hAeq]; exact hsplit.integrable_comp_of_integrable hA
  · rw [hAeq]
    change (∫x:S→E,A (split x) ∂ν)=_
    rw [hsplit.integral_comp' A]
    unfold A
    rw [integral_prod_mul F G,hFN]
    have hGN:(∫v:V→E,G v ∂νV)=∏k:V,∫z:E,f k.val z ∂μ:=hG.2
    rw [hGN]
    congr 1
    exact (Finset.prod_subtype ((Finset.univ.erase i).erase j) (p:=fun k:S=>¬(k=i∨k=j)) (by intro k; simp [Finset.mem_erase]; tauto) (fun k=>∫z:E,f k z ∂μ)).symm

include μ in
/-- Ground and pair L² norms weighted by a measured bounded site test.
The matched pair gets the observable in its actual pair integral;
all other factors have their true product normalization. -/
theorem actual_london_ground_single_site_expectation
    (φ:S→E→ℝ)(hφ:∀i,MemLp (φ i) 2 μ)(hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1)
    (k:S)(T:E→ℝ)(hT:Measurable T){C:ℝ}(hC:0≤C)(hB:∀x,|T x|≤C):
    Integrable (fun x:S→E=>T (x k)*(londonGroundProduct φ x)^2) (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,T (x k)*(londonGroundProduct φ x)^2 ∂Measure.pi (fun _:S=>μ))=
      ∫x:E,T x*(φ k x)^2 ∂μ:=by
  classical
  let f:=fun i:S=>fun x:E=>if i=k then T x*(φ i x)^2 else (φ i x)^2
  have hTest:Integrable (fun x=>T x*(φ k x)^2) μ:=by
    apply ((hφ k).integrable_sq.const_mul C).mono' (hT.aestronglyMeasurable.mul (hφ k).integrable_sq.1)
    apply Eventually.of_forall
    intro x
    change ‖T x*(φ k x)^2‖≤C*(φ k x)^2
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hB x) (sq_nonneg _)
  have hf:∀i,Integrable (f i) μ:=by
    intro i
    by_cases h:i=k
    · subst i; simpa [f] using hTest
    · simpa [f,h] using (hφ i).integrable_sq
  have H:=actual_london_integrable_site_product μ f hf
  have he:(fun x:S→E=>T (x k)*(londonGroundProduct φ x)^2)=fun x=>∏i,f i (x i):=by
    funext x
    unfold londonGroundProduct
    rw [←Finset.prod_pow,←Finset.prod_erase_mul Finset.univ (fun i=>(φ i (x i))^2) (Finset.mem_univ k)]
    rw [←Finset.prod_erase_mul Finset.univ (fun i=>f i (x i)) (Finset.mem_univ k)]
    have hs:(∏i∈Finset.univ.erase k,f i (x i))=∏i∈Finset.univ.erase k,(φ i (x i))^2:=by
      apply Finset.prod_congr rfl
      intro i hi
      simp [f,(Finset.mem_erase.mp hi).1]
    rw [hs]
    simp only [f,if_pos rfl]
    ring
  refine ⟨?_,?_⟩
  · rw [he]; exact H.1
  · rw [he,H.2,←Finset.prod_erase_mul Finset.univ (fun i=>∫z:E,f i z ∂μ) (Finset.mem_univ k)]
    have hProd:(∏i∈Finset.univ.erase k,∫z:E,f i z ∂μ)=1:=by
      apply Finset.prod_eq_one
      intro i hi
      simpa [f,(Finset.mem_erase.mp hi).1] using hNorm i
    rw [hProd,one_mul]
    simp [f]

#print axioms actual_london_pair_integral_factor
#print axioms actual_london_ground_single_site_expectation
end
end LondonLower
