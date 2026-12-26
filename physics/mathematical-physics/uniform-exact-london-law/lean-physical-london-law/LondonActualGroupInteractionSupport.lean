import LondonActualC6UniformNearOptimizer
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {P:Type*} [Fintype P] [DecidableEq P]

lemma london_ground_product_outside_zero (φ:S→E→ℝ)(s:S→ℝ)
    (hφ:∀i x,s i/10≤‖x‖→φ i x=0)(x:S→E)(k:S)(hk:s k/10≤‖x k‖):
    londonGroundProduct φ x=0:=by
  unfold londonGroundProduct
  exact Finset.prod_eq_zero (Finset.mem_univ k) (hφ k _ hk)

lemma london_pair_product_outside_zero (φ:S→E→ℝ)(s:S→ℝ)
    (hφ:∀i x,s i/10≤‖x‖→φ i x=0)(ψ:E→E→ℝ)(i j:S)
    (L:ℝ)(hL:∀k,L≤s k/10)
    (hSuppL:∀x z:E,L≤‖x‖→ψ x z=0)(hSuppR:∀x z:E,L≤‖z‖→ψ x z=0)
    (x:S→E)(k:S)(hk:s k/10≤‖x k‖):
    londonPairOrbitalProduct φ ψ i j x=0:=by
  unfold londonPairOrbitalProduct
  by_cases hi:k=i
  · subst k; rw [hSuppL _ _ ((hL i).trans hk),zero_mul]
  · by_cases hj:k=j
    · subst k; rw [hSuppR _ _ ((hL j).trans hk),zero_mul]
    · rw [Finset.prod_eq_zero (show k∈(Finset.univ.erase i).erase j by simp [hi,hj]) (hφ k _ hk),mul_zero]

/-- Every actual cutoff trial component vanishes outside the true
localized site region; its product with a neutral interaction term
is absolutely integrable, bounded by the physical inverse distance. -/
lemma london_supported_neutral_cross_integrable
    (F H:(S→E)→ℝ)(hF:MemLp F 2 (Measure.pi (fun _:S=>μ)))(hH:MemLp H 2 (Measure.pi (fun _:S=>μ)))
    (s:S→ℝ)(hFS:∀x k,s k/10≤‖x k‖→F x=0)
    (a:E)(ha:0<‖a‖)(i j:S)(hsi:s i≤‖a‖)(hsj:s j≤‖a‖):
    Integrable (fun x:S→E=>F x*H x*londonNeutralPairPotential a (x i) (x j)) (Measure.pi (fun _:S=>μ)) ∧
    |(∫x:S→E,F x*H x*londonNeutralPairPotential a (x i) (x j) ∂Measure.pi (fun _:S=>μ))|≤
      8*‖a‖⁻¹*(∫x:S→E,|F x*H x| ∂Measure.pi (fun _:S=>μ)):=by
  let ν:=Measure.pi (fun _:S=>μ)
  let T:=fun x:S→E=>F x*H x*londonNeutralPairPotential a (x i) (x j)
  have hM:Measurable (fun x:S→E=>londonNeutralPairPotential a (x i) (x j)):=by unfold londonNeutralPairPotential; measurability
  have hP:Integrable (fun x:S→E=>F x*H x) ν:=hF.integrable_mul hH
  have hBound:∀x:S→E,|T x|≤(8*‖a‖⁻¹)*|F x*H x|:=by
    intro x
    by_cases hi:s i/10≤‖x i‖
    · simp [T,hFS x i hi]
    · by_cases hj:s j/10≤‖x j‖
      · simp [T,hFS x j hj]
      · unfold T
        rw [abs_mul,mul_comm (8*‖a‖⁻¹)]
        exact mul_le_mul_of_nonneg_left (london_neutral_pair_uniform_kernel_bound a (x i) (x j) ha
          (by linarith [le_of_not_ge hi]) (by linarith [le_of_not_ge hj])) (abs_nonneg _)
  have hD:=hP.abs.const_mul (8*‖a‖⁻¹)
  have hT:Integrable T ν:=hD.mono' ((hF.1.mul hH.1).mul hM.aestronglyMeasurable)
      (Eventually.of_forall (fun x=>by change ‖T x‖≤_; rw [Real.norm_eq_abs]; exact hBound x))
  refine ⟨hT,?_⟩
  have H1:=integral_mono hT.abs hD hBound
  rw [integral_const_mul] at H1
  exact (abs_integral_le_integral_abs).trans H1

/-- Actual matching product overlap with arbitrary literal pair
observable factors into its two-site value. This is the exact
selection readout pairing used for the physically correlated
upper trial. -/
theorem actual_london_matching_pair_interaction_readout
    (φ:S→E→ℝ)(hφ:∀i,MemLp (φ i) 2 μ)(hNorm:∀i,(∫x:E,φ i x^2 ∂μ)=1)
    (ψ:E→E→ℝ)(V:E→E→ℝ)(i j:S)(hij:i≠j)
    (hI:Integrable (fun p:E×E=>φ i p.1*φ j p.2*ψ p.1 p.2*V p.1 p.2) (μ.prod μ)):
    Integrable (fun x:S→E=>londonGroundProduct φ x*londonPairOrbitalProduct φ ψ i j x*V (x i) (x j))
      (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,londonGroundProduct φ x*londonPairOrbitalProduct φ ψ i j x*V (x i) (x j) ∂Measure.pi (fun _:S=>μ))=
      ∫p:E×E,φ i p.1*φ j p.2*ψ p.1 p.2*V p.1 p.2 ∂μ.prod μ:=by
  let f:=fun k:S=>fun x:E=>(φ k x)^2
  let G:=fun x z:E=>φ i x*φ j z*ψ x z*V x z
  have hEq:(fun x:S→E=>londonGroundProduct φ x*londonPairOrbitalProduct φ ψ i j x*V (x i) (x j))=
      londonPairOrbitalProduct f G i j:=by
    funext x
    unfold londonGroundProduct londonPairOrbitalProduct f G
    rw [←Finset.mul_prod_erase Finset.univ (fun k=>φ k (x k)) (Finset.mem_univ i),
        ←Finset.mul_prod_erase (Finset.univ.erase i) (fun k=>φ k (x k)) (by simp [hij.symm]:j∈Finset.univ.erase i),
        Finset.prod_pow]
    ring
  rw [hEq]
  have H:=actual_london_pair_integral_factor μ f (fun k=>(hφ k).integrable_sq) G hI i j hij
  have hProd:(∏k∈(Finset.univ.erase i).erase j,∫x:E,f k x ∂μ)=1:=Finset.prod_eq_one (fun k _=>hNorm k)
  refine ⟨H.1,?_⟩
  rw [H.2,hProd,mul_one]

#print axioms london_supported_neutral_cross_integrable
#print axioms actual_london_matching_pair_interaction_readout
end
end LondonLower
