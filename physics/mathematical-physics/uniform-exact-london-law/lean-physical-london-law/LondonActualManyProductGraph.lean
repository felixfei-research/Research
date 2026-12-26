import LondonActualRealSpaceC6ArbitraryLocalSpan
import LondonActualGroupComponentDomain
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]

abbrev londonManyMeasure (μ:Measure E)(S:Type*)[Fintype S][DecidableEq S]:Measure (S→E):=Measure.pi (fun _:S=>μ)

def londonManyScalarProduct (f:S→Lp ℝ 2 μ):Lp ℝ 2 (londonManyMeasure μ S):=
  (london_ground_products_memLp_general μ (fun i=>f i) (fun i=>Lp.memLp (f i))).toLp _
lemma london_many_scalar_product_ae (f:S→Lp ℝ 2 μ):∀ᵐx ∂londonManyMeasure μ S,
    londonManyScalarProduct μ f x=∏i,f i (x i):=
  (london_ground_products_memLp_general μ (fun i=>f i) (fun i=>Lp.memLp (f i))).coeFn_toLp

/-- Actual product Haar L² scalar pairing, with arbitrary finite site
orbital lists, not an assumed tensor inner product. -/
theorem actual_london_many_scalar_product_inner (f g:S→Lp ℝ 2 μ):
    ⟪londonManyScalarProduct μ f,londonManyScalarProduct μ g⟫_ℝ=∏i,⟪f i,g i⟫_ℝ:=by
  rw [L2.inner_def]
  have H:(fun x:S→E=>inner ℝ (londonManyScalarProduct μ f x) (londonManyScalarProduct μ g x))=ᶠ[ae (londonManyMeasure μ S)]
      fun x=>∏i,f i (x i)*g i (x i):=by
    filter_upwards [london_many_scalar_product_ae μ f,london_many_scalar_product_ae μ g] with x hx hy
    rw [hx,hy,Finset.prod_mul_distrib];simp [RCLike.inner_apply,mul_comm]
  rw [integral_congr_ae H]
  have h:=actual_london_integrable_site_product μ (fun i x=>f i x*g i x) (fun i=>(Lp.memLp (f i)).integrable_mul (Lp.memLp (g i)))
  rw [h.2];simp_rw [london_l2_mass_pairing]

def londonManyMixedProduct (f:S→Lp ℝ 2 μ)(i:S)(g:Lp E 2 μ)(x:S→E):E:=
  (∏k∈Finset.univ.erase i,f k (x k)) • g (x i)

lemma london_many_mixed_memLp (f:S→Lp ℝ 2 μ)(i:S)(g:Lp E 2 μ):
    MemLp (londonManyMixedProduct μ f i g) 2 (londonManyMeasure μ S):=by
  let ν:=londonManyMeasure μ S
  have hM:AEStronglyMeasurable (fun x:S→E=>∏k∈Finset.univ.erase i,f k (x k)) ν:=by
    have H:=Finset.aestronglyMeasurable_prod (Finset.univ.erase i) (fun k _=>(Lp.memLp (f k)).1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval (fun _:S=>μ) k))
    convert H using 1
    funext x;simp [Function.comp_def,Function.eval]
  have hg:AEStronglyMeasurable (fun x:S→E=>g (x i)) ν:=(Lp.memLp g).1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  have hP:AEStronglyMeasurable (londonManyMixedProduct μ f i g) ν:=hM.smul hg
  apply (memLp_two_iff_integrable_sq_norm hP).2
  let F:=fun k:S=>fun x:E=>if k=i then ‖g x‖^2 else (f k x)^2
  have hF(k:S):Integrable (F k) μ:=by
    by_cases h:k=i
    · simpa [F,h] using (memLp_two_iff_integrable_sq_norm (Lp.memLp g).1).mp (Lp.memLp g)
    · simpa [F,h] using (Lp.memLp (f k)).integrable_sq
  have hE:(fun x:S→E=>‖londonManyMixedProduct μ f i g x‖^2)=(fun x=>∏k,F k (x k)):=by
    funext x
    unfold londonManyMixedProduct
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,←Finset.prod_pow,←Finset.prod_erase_mul Finset.univ (fun k=>F k (x k)) (Finset.mem_univ i)]
    simp only [F,if_pos rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [if_neg (Finset.mem_erase.mp hk).1]
  rw [hE]
  exact (actual_london_integrable_site_product μ F hF).1

def londonManyMixedLp (f:S→Lp ℝ 2 μ)(i:S)(g:Lp E 2 μ):Lp E 2 (londonManyMeasure μ S):=
  (london_many_mixed_memLp μ f i g).toLp _
lemma london_many_mixed_ae (f:S→Lp ℝ 2 μ)(i:S)(g:Lp E 2 μ):∀ᵐx ∂londonManyMeasure μ S,
    londonManyMixedLp μ f i g x=londonManyMixedProduct μ f i g x:=
  (london_many_mixed_memLp μ f i g).coeFn_toLp

/-- A true vector derivative/covariant-factor pairing in one coordinate,
all other sites contribute their physical scalar overlaps. -/
theorem actual_london_many_mixed_product_inner (f h:S→Lp ℝ 2 μ)(i:S)(g k:Lp E 2 μ):
    ⟪londonManyMixedLp μ f i g,londonManyMixedLp μ h i k⟫_ℝ=
      ⟪g,k⟫_ℝ*∏j∈Finset.univ.erase i,⟪f j,h j⟫_ℝ:=by
  let F:=fun j:S=>fun x:E=>if j=i then inner ℝ (g x) (k x) else f j x*h j x
  have hF(j:S):Integrable (F j) μ:=by
    by_cases hj:j=i
    · simpa [F,hj] using L2.integrable_inner (𝕜:=ℝ) g k
    · simpa [F,hj] using (Lp.memLp (f j)).integrable_mul (Lp.memLp (h j))
  rw [L2.inner_def]
  have H:(fun x:S→E=>inner ℝ (londonManyMixedLp μ f i g x) (londonManyMixedLp μ h i k x))=ᶠ[ae (londonManyMeasure μ S)]
      fun x=>∏j,F j (x j):=by
    filter_upwards [london_many_mixed_ae μ f i g,london_many_mixed_ae μ h i k] with x hx hy
    rw [hx,hy]
    unfold londonManyMixedProduct
    rw [real_inner_smul_left,real_inner_smul_right,←Finset.prod_erase_mul Finset.univ (fun j=>F j (x j)) (Finset.mem_univ i)]
    simp only [F,if_pos rfl]
    rw [←mul_assoc,←Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [if_neg (Finset.mem_erase.mp hj).1]
  rw [integral_congr_ae H,(actual_london_integrable_site_product μ F hF).2,←Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  simp only [F,if_pos rfl]
  rw [←L2.inner_def,mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [Finset.mem_erase.mp hj |>.1,london_l2_mass_pairing]

abbrev LondonManyCovariantGraph (μ:Measure E)(S:Type*)[Fintype S][DecidableEq S]:=
  Lp ℝ 2 (londonManyMeasure μ S) × (S→Lp E 2 (londonManyMeasure μ S))

def londonManyTensorGraph (u:S→LondonAtomicH1Graph μ):LondonManyCovariantGraph μ S:=
  (londonManyScalarProduct μ (fun i=>(u i).1),fun i=>londonManyMixedLp μ (fun k=>(u k).1) i (londonAtomicCovCLM μ (u i)))

#print axioms actual_london_many_scalar_product_inner
#print axioms actual_london_many_mixed_product_inner
end
end LondonLower
