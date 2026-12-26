import LondonActualCutoffAtomicFormDomain
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {I:Type*} [Fintype I]

lemma london_ground_products_memLp_general (f:S→E→ℝ)(hf:∀i,MemLp (f i) 2 μ):
    MemLp (londonGroundProduct f) 2 (Measure.pi (fun _:S=>μ)):=by
  have hMeas:AEStronglyMeasurable (londonGroundProduct f) (Measure.pi (fun _:S=>μ)):=by
    unfold londonGroundProduct
    have H:=Finset.aestronglyMeasurable_prod (Finset.univ:Finset S) (fun i _=>(hf i).1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i))
    convert H using 1
    funext x; simp [Function.comp_def,Function.eval]
  apply (memLp_two_iff_integrable_sq hMeas).2
  have hSq:(fun x:S→E=>(londonGroundProduct f x)^2)=fun x=>∏i,(f i (x i))^2:=by
    funext x; unfold londonGroundProduct; rw [Finset.prod_pow]
  rw [hSq]
  exact (actual_london_integrable_site_product μ (fun i x=>(f i x)^2) (fun i=>(hf i).integrable_sq)).1

lemma london_pair_products_memLp_general (f:S→E→ℝ)(hf:∀i,MemLp (f i) 2 μ)
    (ψ:E→E→ℝ)(hψ:MemLp (fun p:E×E=>ψ p.1 p.2) 2 (μ.prod μ))
    (hMeas:Measurable (fun p:E×E=>ψ p.1 p.2))(i j:S)(hij:i≠j):
    MemLp (londonPairOrbitalProduct f ψ i j) 2 (Measure.pi (fun _:S=>μ)):=by
  have hA:AEStronglyMeasurable (londonPairOrbitalProduct f ψ i j) (Measure.pi (fun _:S=>μ)):=by
    unfold londonPairOrbitalProduct
    have hB:Measurable (fun x:S→E=>(x i,x j)):=by fun_prop
    have H:=Finset.aestronglyMeasurable_prod ((Finset.univ.erase i).erase j) (fun k _=>(hf k).1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ k))
    have HH:(AEStronglyMeasurable (fun x:S→E=>∏k∈(Finset.univ.erase i).erase j,f k (x k)) (Measure.pi fun _:S=>μ)):=by
      convert H using 1
      funext x; simp [Function.comp_def,Function.eval]
    exact (hMeas.comp hB).aestronglyMeasurable.mul HH
  apply (memLp_two_iff_integrable_sq hA).2
  have hSq:(fun x:S→E=>(londonPairOrbitalProduct f ψ i j x)^2)=
      londonPairOrbitalProduct (fun k x=>(f k x)^2) (fun x z=>(ψ x z)^2) i j:=by
    funext x; unfold londonPairOrbitalProduct; rw [mul_pow,Finset.prod_pow]
  rw [hSq]
  exact (actual_london_pair_integral_factor μ (fun k x=>(f k x)^2) (fun k=>(hf k).integrable_sq)
    (fun x z=>(ψ x z)^2) hψ.integrable_sq i j hij).1

def londonGroupFormAdmissible (b:I→E)(F:(S→E)→ℝ):Prop:=
    MemLp F 2 (Measure.pi (fun _:S=>μ)) ∧
    (∀i:S,∀j:I,MemLp (fun x:S→E=>londonSiteSlope F x i (b j)) 2 (Measure.pi (fun _:S=>μ))) ∧
    (∀i:S,Integrable (fun x:S→E=>|1-2*‖x i‖⁻¹| *(F x)^2) (Measure.pi (fun _:S=>μ)))

/-- Actual normalized ground products have square-integrable physical
site slopes and absolute nuclear energy once each actual orbital does.
No differentiability or integrability of a supplied group energy is
assumed. -/
theorem actual_london_ground_group_form_admissible (b:I→E)
    (φ:S→E→ℝ)(hφ:∀i,MemLp (φ i) 2 μ)
    (hSl:∀i j,MemLp (fun x:E=>londonAtomicSlope (φ i) x (b j)) 2 μ)
    (hPot:∀i,Integrable (fun x:E=>|1-2*‖x‖⁻¹| *(φ i x)^2) μ):
    londonGroupFormAdmissible μ b (londonGroundProduct φ):=by
  refine ⟨london_ground_products_memLp_general μ φ hφ,?_,?_⟩
  · intro i j
    let f:=fun k:S=>if k=i then (fun x:E=>londonAtomicSlope (φ i) x (b j)) else φ k
    have hf:∀k,MemLp (f k) 2 μ:=by intro k; by_cases h:k=i <;> simp [f,h,hSl,hφ]
    have he:(fun x:S→E=>londonSiteSlope (londonGroundProduct φ) x i (b j))=londonGroundProduct f:=by
      funext x
      rw [actual_london_ground_product_slope]
      unfold londonGroundProduct
      rw [←Finset.mul_prod_erase Finset.univ (fun k=>f k (x k)) (Finset.mem_univ i)]
      simp only [f,if_pos rfl]
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      rw [if_neg (Finset.mem_erase.mp hk).1]
    rw [he]
    exact london_ground_products_memLp_general μ f hf
  · intro i
    let f:=fun k:S=>fun x:E=>if k=i then |1-2*‖x‖⁻¹| *(φ i x)^2 else (φ k x)^2
    have hf:∀k,Integrable (f k) μ:=by
      intro k
      by_cases h:k=i
      · simpa [f,h] using hPot i
      · simpa [f,h] using (hφ k).integrable_sq
    have he:(fun x:S→E=>|1-2*‖x i‖⁻¹| *(londonGroundProduct φ x)^2)=fun x=>∏k,f k (x k):=by
      funext x
      unfold londonGroundProduct
      rw [←Finset.prod_pow,←Finset.mul_prod_erase Finset.univ (fun k=>φ k (x k)^2) (Finset.mem_univ i),
          ←Finset.mul_prod_erase Finset.univ (fun k=>f k (x k)) (Finset.mem_univ i)]
      have h1:(∏k∈Finset.univ.erase i,f k (x k))=∏k∈Finset.univ.erase i,(φ k (x k))^2:=by
        apply Finset.prod_congr rfl
        intro k hk; simp [f,(Finset.mem_erase.mp hk).1]
      rw [h1]
      simp only [f,if_pos rfl]
      ring
    rw [he]
    exact (actual_london_integrable_site_product μ f hf).1

/-- Every physical pair-excited component is form admissible once its
actual two-site slopes and weighted nuclear terms are integrable
(e.g. the preceding smooth compact pair theorem) and the actual
spectator orbital is form admissible. -/
theorem actual_london_pair_group_form_admissible (b:I→E)
    (φ:S→E→ℝ)(hφ:∀i,MemLp (φ i) 2 μ)
    (hSl:∀i j,MemLp (fun x:E=>londonAtomicSlope (φ i) x (b j)) 2 μ)
    (hPot:∀i,Integrable (fun x:E=>|1-2*‖x‖⁻¹| *(φ i x)^2) μ)
    (ψ:E→E→ℝ)(hψ:MemLp (fun p:E×E=>ψ p.1 p.2) 2 (μ.prod μ))
    (hψM:Measurable (fun p:E×E=>ψ p.1 p.2))
    (hLeft:∀j:I,MemLp (fun p:E×E=>londonPairSlopeL ψ p.1 p.2 (b j)) 2 (μ.prod μ))
    (hRight:∀j:I,MemLp (fun p:E×E=>londonPairSlopeR ψ p.1 p.2 (b j)) 2 (μ.prod μ))
    (hLeftM:∀j:I,Measurable (fun p:E×E=>londonPairSlopeL ψ p.1 p.2 (b j)))
    (hRightM:∀j:I,Measurable (fun p:E×E=>londonPairSlopeR ψ p.1 p.2 (b j)))
    (hVLeft:Integrable (fun p:E×E=>|1-2*‖p.1‖⁻¹| *(ψ p.1 p.2)^2) (μ.prod μ))
    (hVRight:Integrable (fun p:E×E=>|1-2*‖p.2‖⁻¹| *(ψ p.1 p.2)^2) (μ.prod μ))
    (i j:S)(hij:i≠j):
    londonGroupFormAdmissible μ b (londonPairOrbitalProduct φ ψ i j):=by
  refine ⟨london_pair_products_memLp_general μ φ hφ ψ hψ hψM i j hij,?_,?_⟩
  · intro k v
    by_cases hki:k=i
    · subst k
      have he:(fun x:S→E=>londonSiteSlope (londonPairOrbitalProduct φ ψ i j) x i (b v))=
          londonPairOrbitalProduct φ (fun x z=>londonPairSlopeL ψ x z (b v)) i j:=by
        funext x; exact actual_london_pair_product_slope_left φ ψ x i j hij (b v)
      rw [he]; exact london_pair_products_memLp_general μ φ hφ _ (hLeft v) (hLeftM v) i j hij
    · by_cases hkj:k=j
      · subst k
        have he:(fun x:S→E=>londonSiteSlope (londonPairOrbitalProduct φ ψ i j) x j (b v))=
            londonPairOrbitalProduct φ (fun x z=>londonPairSlopeR ψ x z (b v)) i j:=by
          funext x; exact actual_london_pair_product_slope_right φ ψ x i j hij (b v)
        rw [he]; exact london_pair_products_memLp_general μ φ hφ _ (hRight v) (hRightM v) i j hij
      · let f:=fun l:S=>if l=k then (fun x:E=>londonAtomicSlope (φ k) x (b v)) else φ l
        have hf:∀l,MemLp (f l) 2 μ:=by intro l; by_cases h:l=k <;> simp [f,h,hSl,hφ]
        have he:(fun x:S→E=>londonSiteSlope (londonPairOrbitalProduct φ ψ i j) x k (b v))=
            londonPairOrbitalProduct f ψ i j:=by
          funext x
          rw [actual_london_pair_product_slope_spectator φ ψ x i j k hki hkj (b v)]
          unfold londonPairOrbitalProduct
          have H:k∈(Finset.univ.erase i).erase j:=by simp [hki,hkj]
          rw [←Finset.mul_prod_erase _ (fun l=>f l (x l)) H]
          have heq:(∏l∈((Finset.univ.erase i).erase j).erase k,f l (x l))=∏l∈((Finset.univ.erase i).erase j).erase k,φ l (x l):=by
            apply Finset.prod_congr rfl
            intro l hl
            simp [f,(Finset.mem_erase.mp hl).1]
          rw [heq]
          simp only [f,if_pos rfl]
          ring
        rw [he]; exact london_pair_products_memLp_general μ f hf ψ hψ hψM i j hij
  · intro k
    let f:=fun l:S=>fun x:E=>(φ l x)^2
    have hf:∀l,Integrable (f l) μ:=fun l=>(hφ l).integrable_sq
    by_cases hki:k=i
    · subst k
      let P:=fun x z:E=>|1-2*‖x‖⁻¹| *(ψ x z)^2
      have he:(fun x:S→E=>|1-2*‖x i‖⁻¹| *(londonPairOrbitalProduct φ ψ i j x)^2)=londonPairOrbitalProduct f P i j:=by
        funext x; unfold londonPairOrbitalProduct f P; rw [mul_pow,Finset.prod_pow]; ring
      rw [he]; exact (actual_london_pair_integral_factor μ f hf P hVLeft i j hij).1
    · by_cases hkj:k=j
      · subst k
        let P:=fun x z:E=>|1-2*‖z‖⁻¹| *(ψ x z)^2
        have he:(fun x:S→E=>|1-2*‖x j‖⁻¹| *(londonPairOrbitalProduct φ ψ i j x)^2)=londonPairOrbitalProduct f P i j:=by
          funext x; unfold londonPairOrbitalProduct f P; rw [mul_pow,Finset.prod_pow]; ring
        rw [he]; exact (actual_london_pair_integral_factor μ f hf P hVRight i j hij).1
      · let g:=fun l:S=>fun x:E=>if l=k then |1-2*‖x‖⁻¹| *(φ k x)^2 else f l x
        have hg:∀l,Integrable (g l) μ:=by
          intro l
          by_cases h:l=k
          · simpa [g,h] using hPot k
          · simpa [g,h] using hf l
        have he:(fun x:S→E=>|1-2*‖x k‖⁻¹| *(londonPairOrbitalProduct φ ψ i j x)^2)=londonPairOrbitalProduct g (fun x z=>ψ x z^2) i j:=by
          funext x
          unfold londonPairOrbitalProduct
          have H:k∈(Finset.univ.erase i).erase j:=by simp [hki,hkj]
          rw [←Finset.mul_prod_erase _ (fun l=>φ l (x l)) H,mul_pow,mul_pow,←Finset.prod_pow,
            ←Finset.mul_prod_erase _ (fun l=>g l (x l)) H]
          have heq:(∏l∈((Finset.univ.erase i).erase j).erase k,g l (x l))=∏l∈((Finset.univ.erase i).erase j).erase k,(φ l (x l))^2:=by
            apply Finset.prod_congr rfl
            intro l hl; simp [g,f,(Finset.mem_erase.mp hl).1]
          rw [heq]
          simp only [g,if_pos rfl]
          ring
        rw [he]; exact (actual_london_pair_integral_factor μ g hg (fun x z=>ψ x z^2) hψ.integrable_sq i j hij).1

#print axioms actual_london_ground_group_form_admissible
#print axioms actual_london_pair_group_form_admissible
end
end LondonLower
