import LondonActualFiniteOrbitalProducts
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]

def londonPairOrbitalProduct (φ:S→E→ℝ)(ψ:E→E→ℝ)(i j:S)(x:S→E):ℝ:=
  ψ (x i) (x j) * ∏k∈(Finset.univ.erase i).erase j,φ k (x k)

def londonTwoAtomLabelEquiv (i j:S)(hij:i≠j): Fin 2≃{k:S//k=i∨k=j} where
  toFun k:=if k=0 then ⟨i,Or.inl rfl⟩ else ⟨j,Or.inr rfl⟩
  invFun k:=if k.val=i then 0 else 1
  left_inv k:=by
    fin_cases k
    · simp
    · simp [Ne.symm hij]
  right_inv k:=by
    obtain ⟨k,hk⟩:=k
    rcases hk with h|h
    · subst k; simp
    · subst k; simp [Ne.symm hij]

include μ in
/-- Actual odd/odd two-site wave tensor and all the other orbitals:
its L² membership and exact pair-only norm are derived by splitting
the genuine finite physical product measure, not by presumed tensor
normalization. No oddness is needed yet. -/
theorem actual_london_pair_product_norm
    (φ:S→E→ℝ)(hφ:∀i,MemLp (φ i) 2 μ)(hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1)
    (ψ:E→E→ℝ)(hψ:MemLp (fun p:E×E=>ψ p.1 p.2) 2 (μ.prod μ))
    (i j:S)(hij:i≠j):
    MemLp (londonPairOrbitalProduct φ ψ i j) 2 (Measure.pi (fun _:S=>μ)) ∧
      (∫x:S→E,(londonPairOrbitalProduct φ ψ i j x)^2 ∂Measure.pi (fun _:S=>μ))=
        ∫p:E×E,(ψ p.1 p.2)^2 ∂μ.prod μ:=by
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
  let G:=londonGroundProduct (fun v:V=>φ v.val)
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
    have h0:(e.symm x) 0=x ui:=by
      change x (eq 0)=_
      rfl
    have h1:(e.symm x) 1=x uj:=by
      change x (eq 1)=_
      rfl
    rw [h0,h1]
  have hFE:F=(fun p:E×E=>ψ p.1 p.2) ∘ ePair:=by funext x; simp [F,Function.comp_def,hE]
  have hFI:Integrable (fun x=>F x^2) νU:=by
    have he:(fun x=>F x^2)=(fun p:E×E=>(ψ p.1 p.2)^2) ∘ ePair:=by funext x; simp [F,Function.comp_def,hE]
    rw [he]; exact hpPair.integrable_comp_of_integrable hψ.integrable_sq
  have hFN:(∫x,F x^2 ∂νU)=(∫p:E×E,(ψ p.1 p.2)^2 ∂μ.prod μ):=by
    have he:(fun x=>F x^2)=(fun p:E×E=>(ψ p.1 p.2)^2) ∘ ePair:=by funext x; simp [F,Function.comp_def,hE]
    rw [he]
    change (∫x:U→E,(fun p:E×E=>(ψ p.1 p.2)^2) (ePair x) ∂νU)=_
    exact hpPair.integral_comp' (fun p:E×E=>(ψ p.1 p.2)^2)
  have hFm:AEStronglyMeasurable F νU:=by
    rw [hFE]
    exact hψ.1.comp_quasiMeasurePreserving hpPair.quasiMeasurePreserving
  have hG:=actual_london_ground_product_norm μ (fun v:V=>φ v.val) (fun v=>hφ v.val) (fun v=>hNorm v.val)
  let split:=MeasurableEquiv.piEquivPiSubtypeProd (fun _:S=>E) (fun k=>k=i∨k=j)
  have hsplit:MeasurePreserving split ν (νU.prod νV):=
    measurePreserving_piEquivPiSubtypeProd (fun _:S=>μ) (fun k=>k=i∨k=j)
  let A:=fun p:(U→E)×(V→E)=>F p.1*G p.2
  have hAeq:londonPairOrbitalProduct φ ψ i j=A ∘ split:=by
    funext x
    unfold londonPairOrbitalProduct A F G londonGroundProduct
    change _=ψ (x i) (x j)*(∏v:V,φ v.val (x v.val))
    congr 1
    exact Finset.prod_subtype _ (by intro k; simp [Finset.mem_erase]; tauto) _
  have hAsq:Integrable (fun p=>A p^2) (νU.prod νV):=by
    have he:(fun p=>A p^2)=fun p:(U→E)×(V→E)=>F p.1^2*G p.2^2:=by funext p; unfold A; rw [mul_pow]
    rw [he]
    exact hFI.mul_prod hG.1.integrable_sq
  have hAm:AEStronglyMeasurable A (νU.prod νV):=hFm.comp_fst.mul hG.1.1.comp_snd
  have hAmem:MemLp A 2 (νU.prod νV):=(memLp_two_iff_integrable_sq hAm).2 hAsq
  have hFullm:AEStronglyMeasurable (londonPairOrbitalProduct φ ψ i j) ν:=by
    rw [hAeq]; exact hAm.comp_quasiMeasurePreserving hsplit.quasiMeasurePreserving
  have hSqeq:(fun x:S→E=>(londonPairOrbitalProduct φ ψ i j x)^2)=(fun p=>A p^2) ∘ split:=by funext x; rw [hAeq]; rfl
  refine ⟨(memLp_two_iff_integrable_sq hFullm).2 (by rw [hSqeq]; exact hsplit.integrable_comp_of_integrable hAsq),?_⟩
  rw [hSqeq]
  change (∫x:S→E,A (split x)^2 ∂ν)=_
  rw [hsplit.integral_comp' (fun p=>A p^2)]
  have he:(fun p=>A p^2)=fun p:(U→E)×(V→E)=>F p.1^2*G p.2^2:=by funext p; unfold A; rw [mul_pow]
  rw [he,integral_prod_mul (fun u=>F u^2) (fun v=>G v^2),hFN,hG.2,mul_one]

#print axioms actual_london_pair_product_norm
end
end LondonLower
