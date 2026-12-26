import LondonActualAtomicBasisForm
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {I:Type*} [Fintype I]

def londonOneBodySiteDensity (b:I→E)(F:(S→E)→ℝ)(x:S→E)(i:S):ℝ:=
    (1/2:ℝ)*((∑j:I,(londonSiteSlope F x i (b j))^2)+(1-2*‖x i‖⁻¹)*F x^2)

def londonPairLeftDensity (b:I→E)(ψ:E→E→ℝ)(x z:E):ℝ:=
    (1/2:ℝ)*((∑j:I,(londonPairSlopeL ψ x z (b j))^2)+(1-2*‖x‖⁻¹)*ψ x z^2)

def londonPairRightDensity (b:I→E)(ψ:E→E→ℝ)(x z:E):ℝ:=
    (1/2:ℝ)*((∑j:I,(londonPairSlopeR ψ x z (b j))^2)+(1-2*‖z‖⁻¹)*ψ x z^2)

def londonPairAtomicForm (b:I→E)(ψ:E→E→ℝ):ℝ:=
    ∫p:E×E,londonPairLeftDensity b ψ p.1 p.2+londonPairRightDensity b ψ p.1 p.2 ∂μ.prod μ

lemma london_form_density_site_sum (b:I→E)(F:(S→E)→ℝ)(x:S→E):
    londonOneBodyBilinearDensity b F F x=∑i:S,londonOneBodySiteDensity b F x i:=by
  unfold londonOneBodyBilinearDensity londonOneBodySiteDensity
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [pow_two,mul_assoc]

lemma london_ground_site_density_factor (b:I→E)(φ:S→E→ℝ)(x:S→E)(i:S):
    londonOneBodySiteDensity b (londonGroundProduct φ) x i=
      londonAtomicFormDensity b (φ i) (x i)*∏k∈Finset.univ.erase i,(φ k (x k))^2:=by
  unfold londonOneBodySiteDensity londonAtomicFormDensity
  simp_rw [actual_london_ground_product_slope,mul_pow]
  unfold londonGroundProduct
  rw [←Finset.mul_prod_erase Finset.univ (fun k=>φ k (x k)) (Finset.mem_univ i),mul_pow]
  rw [←Finset.sum_mul]
  have hSq:(∏ k∈Finset.univ.erase i, φ k (x k))^2=∏k∈Finset.univ.erase i,φ k (x k)^2:=(Finset.prod_pow _ _ _).symm
  rw [←hSq]
  ring

/-- Exact full one-body energy of the real physical ground product.
The site energy factors are not assumed; they arise from actual
Cartesian partial derivative and genuine product Haar integration. -/
theorem actual_london_ground_group_diagonal_form (b:I→E)
    (φ:S→E→ℝ)(hφ:∀i,MemLp (φ i) 2 μ)(hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1)
    (hAtom:∀i,Integrable (londonAtomicFormDensity b (φ i)) μ):
    Integrable (londonOneBodyBilinearDensity b (londonGroundProduct φ) (londonGroundProduct φ)) (Measure.pi (fun _:S=>μ)) ∧
    londonOneBodyForm μ b (londonGroundProduct φ)=∑i:S,londonAtomicForm μ b (φ i):=by
  let ν:=Measure.pi (fun _:S=>μ)
  let T:=fun i:S=>fun k:S=>fun x:E=>if k=i then londonAtomicFormDensity b (φ i) x else (φ k x)^2
  have hTi:∀i k,Integrable (T i k) μ:=by
    intro i k
    by_cases h:k=i
    · subst k; simpa [T] using hAtom i
    · simpa [T,h] using (hφ k).integrable_sq
  have hEq:∀i:S,(fun x:S→E=>londonOneBodySiteDensity b (londonGroundProduct φ) x i)=
      fun x:S→E=>∏k,T i k (x k):=by
    intro i
    funext x
    rw [london_ground_site_density_factor,←Finset.mul_prod_erase Finset.univ (fun k=>T i k (x k)) (Finset.mem_univ i)]
    simp only [T,if_pos rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [if_neg (Finset.mem_erase.mp hk).1]
  have hSite:∀i:S,Integrable (fun x:S→E=>londonOneBodySiteDensity b (londonGroundProduct φ) x i) ν ∧
    (∫x:S→E,londonOneBodySiteDensity b (londonGroundProduct φ) x i ∂ν)=londonAtomicForm μ b (φ i):=by
    intro i
    rw [hEq i]
    have H:=actual_london_integrable_site_product μ (T i) (hTi i)
    refine ⟨H.1,?_⟩
    rw [H.2,←Finset.mul_prod_erase Finset.univ (fun k=>∫x:E,T i k x ∂μ) (Finset.mem_univ i)]
    have h1:(∏k∈Finset.univ.erase i,∫x:E,T i k x ∂μ)=1:=Finset.prod_eq_one (fun k hk=>by simpa [T,(Finset.mem_erase.mp hk).1] using hNorm k)
    rw [h1,mul_one]
    simp [T,londonAtomicForm]
  have hEq2:londonOneBodyBilinearDensity b (londonGroundProduct φ) (londonGroundProduct φ)=
      fun x:S→E=>∑i:S,londonOneBodySiteDensity b (londonGroundProduct φ) x i:=by funext x; exact london_form_density_site_sum b _ x
  refine ⟨?_,?_⟩
  · rw [hEq2]; exact integrable_finset_sum _ (fun i _=>(hSite i).1)
  · unfold londonOneBodyForm
    rw [hEq2,integral_finset_sum _ (fun i _=>(hSite i).1)]
    exact Finset.sum_congr rfl (fun i _=>(hSite i).2)

lemma london_pair_left_density_factor (b:I→E)(φ:S→E→ℝ)(ψ:E→E→ℝ)
    (x:S→E)(i j:S)(hij:i≠j):
    londonOneBodySiteDensity b (londonPairOrbitalProduct φ ψ i j) x i=
      londonPairLeftDensity b ψ (x i) (x j)*∏k∈(Finset.univ.erase i).erase j,(φ k (x k))^2:=by
  unfold londonOneBodySiteDensity londonPairLeftDensity
  simp_rw [actual_london_pair_product_slope_left φ ψ x i j hij,mul_pow]
  unfold londonPairOrbitalProduct
  rw [mul_pow,←Finset.sum_mul,Finset.prod_pow]
  ring

lemma london_pair_right_density_factor (b:I→E)(φ:S→E→ℝ)(ψ:E→E→ℝ)
    (x:S→E)(i j:S)(hij:i≠j):
    londonOneBodySiteDensity b (londonPairOrbitalProduct φ ψ i j) x j=
      londonPairRightDensity b ψ (x i) (x j)*∏k∈(Finset.univ.erase i).erase j,(φ k (x k))^2:=by
  unfold londonOneBodySiteDensity londonPairRightDensity
  simp_rw [actual_london_pair_product_slope_right φ ψ x i j hij,mul_pow]
  unfold londonPairOrbitalProduct
  rw [mul_pow,←Finset.sum_mul,Finset.prod_pow]
  ring

lemma london_pair_spectator_density_factor (b:I→E)(φ:S→E→ℝ)(ψ:E→E→ℝ)
    (x:S→E)(i j k:S)(hki:k≠i)(hkj:k≠j):
    londonOneBodySiteDensity b (londonPairOrbitalProduct φ ψ i j) x k=
      (ψ (x i) (x j))^2*londonAtomicFormDensity b (φ k) (x k)*
        ∏l∈((Finset.univ.erase i).erase j).erase k,(φ l (x l))^2:=by
  have hk:k∈(Finset.univ.erase i).erase j:=by simp [hki,hkj]
  unfold londonOneBodySiteDensity londonAtomicFormDensity
  simp_rw [actual_london_pair_product_slope_spectator φ ψ x i j k hki hkj,mul_pow]
  unfold londonPairOrbitalProduct
  rw [←Finset.mul_prod_erase _ (fun l=>φ l (x l)) hk]
  simp only [mul_pow,←Finset.sum_mul,←Finset.mul_sum,Finset.prod_pow]
  ring

/-- Physical pair-excited one-body energy ledger: exact two-site
kinetic plus Coulomb form plus the normalized spectator atomic
forms multiplied by the genuine two-site norm. -/
theorem actual_london_pair_group_diagonal_form (b:I→E)
    (φ:S→E→ℝ)(hφ:∀i,MemLp (φ i) 2 μ)(hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1)
    (hAtom:∀i,Integrable (londonAtomicFormDensity b (φ i)) μ)
    (ψ:E→E→ℝ)(hψ:MemLp (fun p:E×E=>ψ p.1 p.2) 2 (μ.prod μ))
    (hLeft:Integrable (fun p:E×E=>londonPairLeftDensity b ψ p.1 p.2) (μ.prod μ))
    (hRight:Integrable (fun p:E×E=>londonPairRightDensity b ψ p.1 p.2) (μ.prod μ))
    (i j:S)(hij:i≠j):
    let X:=londonPairOrbitalProduct φ ψ i j
    let N:=∫p:E×E,(ψ p.1 p.2)^2 ∂μ.prod μ
    Integrable (londonOneBodyBilinearDensity b X X) (Measure.pi (fun _:S=>μ)) ∧
    londonOneBodyForm μ b X=londonPairAtomicForm μ b ψ+
      N*(∑k∈(Finset.univ.erase i).erase j,londonAtomicForm μ b (φ k)):=by
  intro X N
  let ν:=Measure.pi (fun _:S=>μ)
  let T:Finset S:=(Finset.univ.erase i).erase j
  let f:=fun k:S=>fun x:E=>(φ k x)^2
  have hf:∀k,Integrable (f k) μ:=fun k=>(hφ k).integrable_sq
  have hfN:∀k,(∫x:E,f k x ∂μ)=1:=hNorm
  have hT:(∏k∈T,∫x:E,f k x ∂μ)=1:=Finset.prod_eq_one (fun k _=>hfN k)
  have hLi:=actual_london_pair_integral_factor μ f hf (londonPairLeftDensity b ψ) hLeft i j hij
  have hRi:=actual_london_pair_integral_factor μ f hf (londonPairRightDensity b ψ) hRight i j hij
  have heL:(fun x:S→E=>londonOneBodySiteDensity b X x i)=londonPairOrbitalProduct f (londonPairLeftDensity b ψ) i j:=by
    funext x
    unfold X londonPairOrbitalProduct
    change _=londonPairLeftDensity b ψ (x i) (x j)*∏k∈T,f k (x k)
    exact london_pair_left_density_factor b φ ψ x i j hij
  have heR:(fun x:S→E=>londonOneBodySiteDensity b X x j)=londonPairOrbitalProduct f (londonPairRightDensity b ψ) i j:=by
    funext x
    unfold X londonPairOrbitalProduct
    change _=londonPairRightDensity b ψ (x i) (x j)*∏k∈T,f k (x k)
    exact london_pair_right_density_factor b φ ψ x i j hij
  have hLsite:Integrable (fun x:S→E=>londonOneBodySiteDensity b X x i) ν ∧
      (∫x:S→E,londonOneBodySiteDensity b X x i ∂ν)=∫p:E×E,londonPairLeftDensity b ψ p.1 p.2 ∂μ.prod μ:=by
    rw [heL]
    refine ⟨hLi.1,?_⟩
    rw [hLi.2,hT,mul_one]
  have hRsite:Integrable (fun x:S→E=>londonOneBodySiteDensity b X x j) ν ∧
      (∫x:S→E,londonOneBodySiteDensity b X x j ∂ν)=∫p:E×E,londonPairRightDensity b ψ p.1 p.2 ∂μ.prod μ:=by
    rw [heR]
    refine ⟨hRi.1,?_⟩
    rw [hRi.2,hT,mul_one]
  have hSsite:∀k∈T,Integrable (fun x:S→E=>londonOneBodySiteDensity b X x k) ν∧
      (∫x:S→E,londonOneBodySiteDensity b X x k ∂ν)=N*londonAtomicForm μ b (φ k):=by
    intro k hk
    let q:=fun l:S=>fun x:E=>if l=k then londonAtomicFormDensity b (φ k) x else f l x
    have hq:∀l,Integrable (q l) μ:=by intro l; by_cases h:l=k <;> simp [q,h,hAtom,hf]
    have hEq:(fun x:S→E=>londonOneBodySiteDensity b X x k)=londonPairOrbitalProduct q (fun x z=>ψ x z^2) i j:=by
      funext x
      have hk':k≠j∧k≠i:=⟨(Finset.mem_erase.mp hk).1,(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1⟩
      unfold X londonPairOrbitalProduct
      change londonOneBodySiteDensity b (londonPairOrbitalProduct φ ψ i j) x k=ψ (x i) (x j)^2*∏l∈T,q l (x l)
      rw [london_pair_spectator_density_factor b φ ψ x i j k hk'.2 hk'.1,
          ←Finset.mul_prod_erase T (fun l=>q l (x l)) hk,mul_assoc]
      simp only [q,if_pos rfl]
      congr 2
      apply Finset.prod_congr rfl
      intro l hl
      rw [if_neg (Finset.mem_erase.mp hl).1]
    rw [hEq]
    have H:=actual_london_pair_integral_factor μ q (hq) (fun x z=>ψ x z^2) hψ.integrable_sq i j hij
    refine ⟨H.1,?_⟩
    rw [H.2,←Finset.mul_prod_erase T (fun l=>∫x:E,q l x ∂μ) hk]
    have h1:(∏l∈T.erase k,∫x:E,q l x ∂μ)=1:=Finset.prod_eq_one (fun l hl=>by simpa [q,(Finset.mem_erase.mp hl).1] using hfN l)
    rw [h1,mul_one]
    simp [q,N,londonAtomicForm]
  have hAll:∀k:S,Integrable (fun x:S→E=>londonOneBodySiteDensity b X x k) ν:=by
    intro k
    by_cases hi:k=i
    · simpa [hi] using hLsite.1
    · by_cases hj:k=j
      · simpa [hj] using hRsite.1
      · exact (hSsite k (by simp [T,hi,hj])).1
  have he:londonOneBodyBilinearDensity b X X=fun x:S→E=>∑k:S,londonOneBodySiteDensity b X x k:=by funext x; exact london_form_density_site_sum b X x
  refine ⟨?_,?_⟩
  · rw [he]; exact integrable_finset_sum _ (fun k _=>hAll k)
  · unfold londonOneBodyForm londonPairAtomicForm
    rw [he,integral_finset_sum _ (fun k _=>hAll k),integral_add hLeft hRight]
    rw [←Finset.sum_erase_add Finset.univ (fun k=>∫x:S→E,londonOneBodySiteDensity b X x k ∂ν) (Finset.mem_univ i)]
    rw [←Finset.sum_erase_add (Finset.univ.erase i) (fun k=>∫x:S→E,londonOneBodySiteDensity b X x k ∂ν) (show j∈Finset.univ.erase i from by simp [hij.symm])]
    rw [hLsite.2,hRsite.2]
    have hS:(∑k∈T,∫x:S→E,londonOneBodySiteDensity b X x k ∂ν)=N*(∑k∈T,londonAtomicForm μ b (φ k)):=by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k hk=>(hSsite k hk).2)
    change (∑k∈T,∫x:S→E,londonOneBodySiteDensity b X x k ∂ν)+_+_ = _
    rw [hS]
    ring

#print axioms actual_london_ground_group_diagonal_form
#print axioms actual_london_pair_group_diagonal_form
end
end LondonLower
