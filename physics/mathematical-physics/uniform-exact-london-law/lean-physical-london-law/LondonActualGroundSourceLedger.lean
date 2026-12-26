import LondonActualPotentialLinearity

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Metric Set Filter
open scoped BigOperators InnerProductSpace Topology
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J S:Type*} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

def londonCellGroundScalar (ζ Φ:E→ℝ)(T ell:ℝ)(y:E)(g:E→ℝ):ℝ:=
  ∫x in ball (0:E) ell,londonPhysicalDefectPotential μ ζ Φ T y x*(g x)^2 ∂μ

/-- Actual one-source ground scalar is integrable and bounded by
twice the actual single-source potential upper bound. -/
theorem actual_london_ground_source_scalar_bound
    (hDim:Module.finrank ℝ E=3)(ζ Φ:E→ℝ)(hζ:Continuous ζ)
    (hζint:Integrable ζ μ)(hMass:(∫x,ζ x ∂μ)=1)(hPos:∀x,0≤ζ x)
    (hΦ:Continuous Φ){T ell A:ℝ}(hT:0<T)(hA:0≤A)(hBound:∀x,|Φ x|≤A)
    (y:E)(g:E→ℝ)(hg:MemLp g 2 (μ.restrict (ball (0:E) ell)))
    (hNorm:(∫x in ball (0:E) ell,(g x)^2 ∂μ)=1):
    IntegrableOn (fun x=>londonPhysicalDefectPotential μ ζ Φ T y x*(g x)^2) (ball (0:E) ell) μ ∧
    |londonCellGroundScalar μ ζ Φ T ell y g|≤2*A := by
  let ν:=μ.restrict (ball (0:E) ell)
  let W:=londonPhysicalDefectPotential μ ζ Φ T y
  have hW:AEStronglyMeasurable W ν:=(actual_london_physical_potential_measurable μ ζ Φ hζ hΦ T y).aestronglyMeasurable
  have hB:∀x,|W x|≤2*A:=actual_london_single_source_potential_bound μ hDim ζ Φ hζint hMass hPos hΦ hT hA hBound y
  have hI:Integrable (fun x=>W x*(g x)^2) ν:=by
    apply (hg.integrable_sq.const_mul (2*A)).mono' (hW.mul hg.integrable_sq.1)
    apply Eventually.of_forall
    intro x
    change ‖W x*(g x)^2‖≤2*A*(g x)^2
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hB x) (sq_nonneg _)
  have H:=integral_mono hI.abs (hg.integrable_sq.const_mul (2*A))
    (show (fun x=>|W x*(g x)^2|)≤fun x=>2*A*(g x)^2 by
      intro x
      change |W x*(g x)^2|≤2*A*(g x)^2
      rw [abs_mul,abs_of_nonneg (show 0≤(g x)^2 by positivity)]
      exact mul_le_mul_of_nonneg_right (hB x) (sq_nonneg _))
  rw [integral_const_mul,hNorm,mul_one] at H
  exact ⟨hI,(abs_integral_le_integral_abs (f:=fun x=>W x*(g x)^2) (μ:=ν)).trans H⟩

theorem actual_london_ground_source_scalar_sum
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(Φ:J→E→ℝ)(hζ:Continuous ζ)
    (hζint:Integrable ζ μ)(hMass:(∫x,ζ x ∂μ)=1)(hPos:∀x,0≤ζ x)
    (hΦ:∀j,Continuous (Φ j)){T ell:ℝ}(hT:0<T)(A:J→ℝ)(hA:∀j,0≤A j)
    (hBound:∀j x,|Φ j x|≤A j)(y:E)(g:E→ℝ)
    (hg:MemLp g 2 (μ.restrict (ball (0:E) ell)))(hNorm:(∫x in ball (0:E) ell,(g x)^2 ∂μ)=1):
    londonCellGroundScalar μ ζ (fun x=>∑j,Φ j x) T ell y g=
      ∑j,londonCellGroundScalar μ ζ (Φ j) T ell y g:=by
  unfold londonCellGroundScalar
  simp_rw [actual_london_source_sum_potential μ ζ Φ hζint hΦ hT A hBound,Finset.sum_mul]
  exact integral_finset_sum _ (fun j _=>(actual_london_ground_source_scalar_bound μ hDim ζ (Φ j)
    hζ hζint hMass hPos (hΦ j) hT (hA j) (hBound j) y g hg hNorm).1)

/-- True scalar ground compression budget over arbitrary actual source
centers. The classical remote harmonic averaging identity is supplied
only per remote source, not as the final sum; geometry gives at most
one exceptional neutral site per exterior source. -/
theorem actual_london_ground_exterior_ledger
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(Φ:J→E→ℝ)(hζ:Continuous ζ)
    (hζint:Integrable ζ μ)(hMass:(∫x,ζ x ∂μ)=1)(hPos:∀x,0≤ζ x)
    (hΦ:∀j,Continuous (Φ j))(A:J→ℝ)(hA:∀j,0≤A j)(hBound:∀j x,|Φ j x|≤A j)
    (external:Finset J)(z:J→E){AExt:ℝ}(hExt:0≤AExt)(hExtBound:∀j∈external,A j≤AExt)
    (y:S→E)(s ell T R:S→ℝ)(hs:∀i,0<s i)(hsep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hR:∀i,R i≤s i/100)(hT:∀i,0<T i)(g:S→E→ℝ)
    (hg:∀i,MemLp (g i) 2 (μ.restrict (ball (0:E) (ell i))))
    (hNorm:∀i,(∫x in ball (0:E) (ell i),(g i x)^2 ∂μ)=1)
    (hRemote:∀i j,j∉external∨z j∉ball (y i) (R i)→
      londonCellGroundScalar μ ζ (Φ j) (T i) (ell i) (y i) (g i)=0):
    (∑i,|londonCellGroundScalar μ ζ (fun x=>∑j,Φ j x) (T i) (ell i) (y i) (g i)|)≤
      2*AExt*(external.card:ℝ) := by
  let d:=fun i j=>londonCellGroundScalar μ ζ (Φ j) (T i) (ell i) (y i) (g i)
  have hD (i:S)(j:J):|d i j|≤2*A j:=
    (actual_london_ground_source_scalar_bound μ hDim ζ (Φ j) hζ hζint hMass hPos (hΦ j)
      (hT i) (hA j) (hBound j) (y i) (g i) (hg i) (hNorm i)).2
  have hOne(j:J):(∑i,|d i j|) ≤ (if j∈external then 2*AExt else 0) := by
    by_cases hj:j∈external
    · rw [if_pos hj]
      by_cases h:∃i,z j∈ball (y i) (R i)
      · obtain ⟨i,hi⟩:=h
        rw [Finset.sum_eq_single i]
        · exact (hD i j).trans (by linarith only [hExtBound j hj])
        · intro k _ hki
          have hk:z j∉ball (y k) (R k):=fun hh=>hki
            (actual_exterior_unique_neighborhood y s R hs hsep hR (z j) hh hi)
          rw [show d k j=0 from hRemote k j (Or.inr hk),abs_zero]
        · simp
      · have H:∀i,d i j=0:=fun i=>hRemote i j (Or.inr (fun hi=>h ⟨i,hi⟩))
        simp [H,hExt]
    · rw [if_neg hj]
      have H:∀i,d i j=0:=fun i=>hRemote i j (Or.inl hj)
      simp [H]
  calc
    _=∑i,|∑j,d i j|:=by
      apply Finset.sum_congr rfl
      intro i _
      rw [actual_london_ground_source_scalar_sum μ hDim ζ Φ hζ hζint hMass hPos hΦ (hT i) A hA hBound
        (y i) (g i) (hg i) (hNorm i)]
    _≤∑i,∑j,|d i j|:=Finset.sum_le_sum (fun i _=>Finset.abs_sum_le_sum_abs _ _)
    _=∑j,∑i,|d i j|:=Finset.sum_comm
    _≤∑j,if j∈external then 2*AExt else 0:=Finset.sum_le_sum (fun j _=>hOne j)
    _=2*AExt*(external.card:ℝ):=by
      rw [←Finset.sum_filter]
      simp [nsmul_eq_mul,mul_comm]

#print axioms actual_london_ground_source_scalar_bound
#print axioms actual_london_ground_source_scalar_sum
#print axioms actual_london_ground_exterior_ledger
end
end LondonLower
