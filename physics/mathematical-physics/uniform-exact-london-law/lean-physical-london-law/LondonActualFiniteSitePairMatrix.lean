import LondonActualFiniteSiteTensorMass
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 20000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S ι:Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]

def londonSiteLocalPairMatrix (φ:S→Option ι→E→ℝ)(V:E×E→ℝ)(s t:S)(r₁ r₂ q₁ q₂:Option ι):ℝ:=
  ∫p:E×E,V p*(φ s r₁ p.1*φ s q₁ p.1)*(φ t r₂ p.2*φ t q₂ p.2) ∂μ.prod μ

lemma london_site_local_pair_matrix_integrable (φ:S→Option ι→E→ℝ)
    (hφ:∀s t,MemLp (φ s t) 2 μ)(V:E×E→ℝ)(hV:Measurable V){C:ℝ}(hC:0≤C)(hB:∀p,|V p|≤C)
    (s t:S)(r₁ r₂ q₁ q₂:Option ι):
    Integrable (fun p:E×E=>V p*(φ s r₁ p.1*φ s q₁ p.1)*(φ t r₂ p.2*φ t q₂ p.2)) (μ.prod μ):=by
  let A:=fun p:E×E=>(φ s r₁ p.1*φ s q₁ p.1)*(φ t r₂ p.2*φ t q₂ p.2)
  have hA:Integrable A (μ.prod μ):=((hφ s r₁).integrable_mul (hφ s q₁)).mul_prod ((hφ t r₂).integrable_mul (hφ t q₂))
  have H:Integrable (fun p:E×E=>V p*A p) (μ.prod μ):=by
    have hVm:AEStronglyMeasurable V (μ.prod μ):=hV.aestronglyMeasurable
    have hM:AEStronglyMeasurable (fun p:E×E=>V p*A p) (μ.prod μ):=hVm.mul hA.1
    apply (hA.norm.const_mul C).mono' hM
    filter_upwards [] with p
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB p) (norm_nonneg _)
  convert H using 1
  funext p
  unfold A
  ring

/-- Actual two-site potential matrix element in a many-body finite
product. Orthogonality of all spectator coordinates is an exact
product of Kronecker factors, including nonadjacent site labels. -/
theorem actual_london_site_tensor_pair_matrix {home:ι→S}(φ:S→Option ι→E→ℝ)
    (hφ:∀s t,MemLp (φ s t) 2 μ)
    (hOrtho:∀s t u,(∫x:E,φ s t x*φ s u x ∂μ)=if t=u then 1 else 0)
    (V:E×E→ℝ)(hV:Measurable V){C:ℝ}(hC:0≤C)(hB:∀p,|V p|≤C)
    (s t:S)(hs:s≠t)(c d:LondonSiteOccupation home):
    Integrable (fun x:S→E=>V (x s,x t)*londonSiteBasisProduct φ c x*londonSiteBasisProduct φ d x) (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,V (x s,x t)*londonSiteBasisProduct φ c x*londonSiteBasisProduct φ d x ∂Measure.pi (fun _:S=>μ))=
      londonSiteLocalPairMatrix μ φ V s t (c.val s) (c.val t) (d.val s) (d.val t)*
        ∏k∈(Finset.univ.erase s).erase t,(if c.val k=d.val k then 1 else 0):=by
  let f:=fun k x=>φ k (c.val k) x*φ k (d.val k) x
  let P:=fun x z:E=>V (x,z)*f s x*f t z
  have hf(k:S):Integrable (f k) μ:=(hφ k _).integrable_mul (hφ k _)
  have hP:Integrable (fun p:E×E=>P p.1 p.2) (μ.prod μ):=
    london_site_local_pair_matrix_integrable μ φ hφ V hV hC hB s t _ _ _ _
  have H:=actual_london_pair_integral_factor μ f hf P hP s t hs
  have he:(fun x:S→E=>V (x s,x t)*londonSiteBasisProduct φ c x*londonSiteBasisProduct φ d x)=londonPairOrbitalProduct f P s t:=by
    funext x
    unfold londonSiteBasisProduct londonPairOrbitalProduct P
    rw [mul_assoc,←Finset.prod_mul_distrib]
    change V (x s,x t)*(∏k:S,f k (x k))=_
    have hS:s∈(Finset.univ:Finset S):=Finset.mem_univ _
    have hT:t∈(Finset.univ:Finset S).erase s:=Finset.mem_erase.mpr ⟨Ne.symm hs,Finset.mem_univ _⟩
    rw [←Finset.mul_prod_erase _ _ hS,←Finset.mul_prod_erase _ _ hT]
    ring
  rw [he]
  refine ⟨H.1,?_⟩
  rw [H.2]
  change londonSiteLocalPairMatrix μ φ V s t (c.val s) (c.val t) (d.val s) (d.val t)*
    (∏k∈(Finset.univ.erase s).erase t,∫z:E,f k z ∂μ)=_
  simp_rw [f,hOrtho]

/-- Actual matrix coefficient of the extracted vacuum-to-two-mode
creation block, from literal Coulomb/dipole multiplication and
the physical tensor wave. -/
theorem actual_london_site_tensor_creation_matrix {home:ι→S}(φ:S→Option ι→E→ℝ)
    (hφ:∀s t,MemLp (φ s t) 2 μ)
    (hOrtho:∀s t u,(∫x:E,φ s t x*φ s u x ∂μ)=if t=u then 1 else 0)
    (V:E×E→ℝ)(hV:Measurable V){C:ℝ}(hC:0≤C)(hB:∀p,|V p|≤C)
    (i j:ι)(h:home i≠home j)(c:LondonSiteOccupation home)
    (hi:c.val (home i)=none)(hj:c.val (home j)=none):
    (∫x:S→E,V (x (home i),x (home j))*londonSiteBasisProduct φ c x*
      londonSiteBasisProduct φ (londonSiteExcitePair home c i j h) x ∂Measure.pi (fun _:S=>μ))=
      londonSiteLocalPairMatrix μ φ V (home i) (home j) none none (some i) (some j):=by
  rw [(actual_london_site_tensor_pair_matrix μ φ hφ hOrtho V hV hC hB (home i) (home j) h c _).2]
  have hEi:(londonSiteExcitePair home c i j h).val (home i)=some i:=by
    change Function.update (Function.update c.val (home i) (some i)) (home j) (some j) (home i)=some i
    rw [Function.update_of_ne h,Function.update_self]
  have hEj:(londonSiteExcitePair home c i j h).val (home j)=some j:=by
    change Function.update (Function.update c.val (home i) (some i)) (home j) (some j) (home j)=some j
    rw [Function.update_self]
  rw [hi,hj,hEi,hEj]
  have H:(∏k∈(Finset.univ.erase (home i)).erase (home j), (if c.val k=(londonSiteExcitePair home c i j h).val k then (1:ℝ) else 0))=1:=by
    apply Finset.prod_eq_one
    intro k hk
    have hk1:k≠home i:=(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hk2:k≠home j:=(Finset.mem_erase.mp hk).1
    have Hk:(londonSiteExcitePair home c i j h).val k=c.val k:=by
      change Function.update (Function.update c.val (home i) (some i)) (home j) (some j) k=c.val k
      rw [Function.update_of_ne hk2,Function.update_of_ne hk1]
    simp [Hk]
  rw [H,mul_one]

#print axioms actual_london_site_tensor_pair_matrix
#print axioms actual_london_site_tensor_creation_matrix
end
end LondonLower
