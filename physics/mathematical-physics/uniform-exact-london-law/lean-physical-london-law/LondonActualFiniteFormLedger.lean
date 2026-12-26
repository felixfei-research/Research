import LondonActualGroupDiagonalForm
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {I:Type*} [Fintype I]
variable {P:Type*} [Fintype P] [DecidableEq P]

lemma london_site_slope_finset_sum (F:P→(S→E)→ℝ)(c:P→ℝ)
    (x:S→E)(i:S)(v:E)
    (hF:∀p,DifferentiableAt ℝ (fun t:ℝ=>F p (londonSiteLine x i v t)) 0):
    londonSiteSlope (fun x=>∑p,c p*F p x) x i v=∑p,c p*londonSiteSlope (F p) x i v:=by
  unfold londonSiteSlope
  have hD:∀p:P,(p∈Finset.univ)→HasDerivAt (fun t:ℝ=>c p*F p (londonSiteLine x i v t))
      (c p*deriv (fun t:ℝ=>F p (londonSiteLine x i v t)) 0) 0:=
      fun p _=>(hF p).hasDerivAt.const_mul (c p)
  have H:=HasDerivAt.sum hD
  have he:(fun t:ℝ=>∑p,c p*F p (londonSiteLine x i v t))=
      ∑p,(fun t:ℝ=>c p*F p (londonSiteLine x i v t)):=by funext t; simp
  rw [he,H.deriv]

/-- A finite physical one-body form of a linear superposition expands
exactly into its genuine bilinear terms, provided the actual site
slopes exist almost everywhere and the explicit products integrate.
This uses actual derivatives of the superposed wave. -/
lemma london_one_body_form_finset_sum (b:I→E)(F:P→(S→E)→ℝ)(c:P→ℝ)
    (hDiff:∀ᵐx:S→E ∂Measure.pi (fun _:S=>μ),∀p i j,DifferentiableAt ℝ (fun t:ℝ=>F p (londonSiteLine x i (b j) t)) 0)
    (hI:∀p q,Integrable (londonOneBodyBilinearDensity b (F p) (F q)) (Measure.pi (fun _:S=>μ))):
    Integrable (londonOneBodyBilinearDensity b (fun x=>∑p,c p*F p x) (fun x=>∑p,c p*F p x)) (Measure.pi (fun _:S=>μ)) ∧
    londonOneBodyForm μ b (fun x=>∑p,c p*F p x)=
      ∑p,∑q,c p*c q*(∫x:S→E,londonOneBodyBilinearDensity b (F p) (F q) x ∂Measure.pi (fun _:S=>μ)):=by
  let ν:=Measure.pi (fun _:S=>μ)
  let W:=fun x:S→E=>∑p,c p*F p x
  have hEq:londonOneBodyBilinearDensity b W W=ᶠ[ae ν]fun x:S→E=>∑p,∑q,c p*c q*londonOneBodyBilinearDensity b (F p) (F q) x:=by
    filter_upwards [hDiff] with x hx
    unfold londonOneBodyBilinearDensity W
    simp_rw [london_site_slope_finset_sum F c x _ _ (fun p=>hx p _ _)]
    have hExpand(v:P→ℝ):(∑p,c p*v p)*(∑q,c q*v q)=∑p,∑q,c p*c q*(v p*v q):=by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      ring
    have hPot(i:S):
        (1-2*‖x i‖⁻¹)*(∑p,c p*F p x)*(∑q,c q*F q x)=
        ∑p,∑q,c p*c q*((1-2*‖x i‖⁻¹)*F p x*F q x):=by
      rw [mul_assoc,hExpand,Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      ring
    let Y:=fun i:S=>fun p q:P=>(∑j:I,londonSiteSlope (F p) x i (b j)*londonSiteSlope (F q) x i (b j))+
      (1-2*‖x i‖⁻¹)*F p x*F q x
    have hSite:∀i:S,
      (∑j:I,(∑p,c p*londonSiteSlope (F p) x i (b j))*(∑q,c q*londonSiteSlope (F q) x i (b j)))+
      (1-2*‖x i‖⁻¹)*(∑p,c p*F p x)*(∑q,c q*F q x)=
      ∑p,∑q,c p*c q*Y i p q:=by
      intro i
      simp_rw [hExpand,hPot]
      have hSwap:(∑j:I,∑p,∑q,c p*c q*(londonSiteSlope (F p) x i (b j)*londonSiteSlope (F q) x i (b j)))=
          ∑p,∑q,∑j:I,c p*c q*(londonSiteSlope (F p) x i (b j)*londonSiteSlope (F q) x i (b j)):=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_comm]
      rw [hSwap,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      rw [←Finset.mul_sum]
      unfold Y
      ring
    simp_rw [hSite]
    change (1/2:ℝ)*(∑i:S,∑p,∑q,c p*c q*Y i p q)=
      ∑p,∑q,c p*c q*((1/2:ℝ)*(∑i:S,Y i p q))
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hInt:Integrable (fun x:S→E=>∑p,∑q,c p*c q*londonOneBodyBilinearDensity b (F p) (F q) x) ν:=
    integrable_finset_sum _ (fun p _=>integrable_finset_sum _ (fun q _=>(hI p q).const_mul _))
  refine ⟨hInt.congr hEq.symm,?_⟩
  unfold londonOneBodyForm
  rw [integral_congr_ae hEq,integral_finset_sum _ (fun p _=>integrable_finset_sum _ (fun q _=>(hI p q).const_mul _))]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_finset_sum _ (fun q _=>(hI p q).const_mul _)]
  apply Finset.sum_congr rfl
  intro q _
  rw [integral_const_mul]

/-- Finite physical form of mutually form-orthogonal waves. -/
theorem actual_london_finite_orthogonal_one_body_form (b:I→E)(F:P→(S→E)→ℝ)(c:P→ℝ)
    (hDiff:∀ᵐx:S→E ∂Measure.pi (fun _:S=>μ),∀p i j,DifferentiableAt ℝ (fun t:ℝ=>F p (londonSiteLine x i (b j) t)) 0)
    (hI:∀p q,Integrable (londonOneBodyBilinearDensity b (F p) (F q)) (Measure.pi (fun _:S=>μ)))
    (hOrth:∀p q,p≠q→(∫x:S→E,londonOneBodyBilinearDensity b (F p) (F q) x ∂Measure.pi (fun _:S=>μ))=0):
    Integrable (londonOneBodyBilinearDensity b (fun x=>∑p,c p*F p x) (fun x=>∑p,c p*F p x)) (Measure.pi (fun _:S=>μ)) ∧
    londonOneBodyForm μ b (fun x=>∑p,c p*F p x)=∑p,c p^2*londonOneBodyForm μ b (F p):=by
  obtain ⟨hInt,hEq⟩:=london_one_body_form_finset_sum μ b F c hDiff hI
  refine ⟨hInt,?_⟩
  rw [hEq]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single p]
  · unfold londonOneBodyForm; ring
  · intro q _ hqp; rw [hOrth p q hqp.symm,mul_zero]
  · simp

lemma london_one_body_scaling (b:I→E)(F:(S→E)→ℝ)(c:ℝ):
    londonOneBodyBilinearDensity b (fun x=>c*F x) (fun x=>c*F x)=
      fun x:S→E=>c^2*londonOneBodyBilinearDensity b F F x:=by
  have H:∀x:S→E,∀i:S,∀v:E,londonSiteSlope (fun x=>c*F x) x i v=c*londonSiteSlope F x i v:=by
    intro x i v
    unfold londonSiteSlope
    exact deriv_const_mul_field c
  funext x
  unfold londonOneBodyBilinearDensity
  simp_rw [H]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hSum:(∑j:I,c*londonSiteSlope F x i (b j)*(c*londonSiteSlope F x i (b j)))=
      c^2*(∑j:I,londonSiteSlope F x i (b j)*londonSiteSlope F x i (b j)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  rw [hSum]
  ring

/-- Exact quadratic scaling of actual physical one-body form. -/
lemma london_one_body_form_scaling (b:I→E)(F:(S→E)→ℝ)(c:ℝ):
    londonOneBodyForm μ b (fun x=>c*F x)=c^2*londonOneBodyForm μ b F:=by
  unfold londonOneBodyForm
  rw [london_one_body_scaling,integral_const_mul]

#print axioms actual_london_finite_orthogonal_one_body_form
#print axioms london_one_body_form_scaling
end
end LondonLower
