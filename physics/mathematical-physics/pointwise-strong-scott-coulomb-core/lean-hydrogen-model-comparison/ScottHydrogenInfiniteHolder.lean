import ScottNegativeEigenSpectralCell

namespace ScottKinetic
noncomputable section
open ScottFourier ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
local notation "X" => Space 3
set_option maxHeartbeats 700000

/-- Nonnegative summable density series inherit a common local
mass-based Hölder bound by limits of actual finite sums. Only pointwise
summability and integrability of the full density are needed. -/
theorem infinite_density_holder_sum (d:ℕ→X→ℝ)(m:ℕ→ℝ)(a:X→ℝ){K:ℝ}(hK:0≤K)
    (hn:∀ j x,0≤d j x)(hi:∀ j,IntegrableOn (d j) (ball (0:X) 4))
    (hm:∀ j,m j=∫ x in ball (0:X) 4,d j x)
    (hs:∀ x,HasSum (fun j=>d j x) (a x))(ha:IntegrableOn a (ball (0:X) 4))
    (h:∀ j,d j 0≤K*m j ∧
      ∀ y∈ball (0:X) 1,|d j y-d j 0|≤K*m j*Real.sqrt (dist y 0)):
    PhysicalDensityHolder a K:=by
  have hM(N:ℕ):(∑ j∈Finset.range N,m j)≤∫ x in ball (0:X) 4,a x:=by
    simp_rw [hm]
    rw [←integral_finset_sum _ (fun j _=>hi j)]
    exact integral_mono (integrable_finset_sum _ (fun j _=>hi j)) ha (fun x=>by
      rw [←(hs x).tsum_eq]
      exact (hs x).summable.sum_le_tsum _ (fun j _=>hn j x))
  have h0:0≤a 0:=ge_of_tendsto' (hs 0).tendsto_sum_nat (fun N=>Finset.sum_nonneg (fun j _=>hn j 0))
  have hc:∀ N,(∑ j∈Finset.range N,d j 0)≤K*(∫ x in ball (0:X) 4,a x):=by
    intro N
    calc
      _≤∑ j∈Finset.range N,K*m j:=Finset.sum_le_sum (fun j _=>(h j).1)
      _=K*∑ j∈Finset.range N,m j:=by rw [Finset.mul_sum]
      _≤_:=mul_le_mul_of_nonneg_left (hM N) hK
  refine ⟨⟨h0,le_of_tendsto' (hs 0).tendsto_sum_nat hc⟩,?_⟩
  intro y hy
  have ht:=((hs y).tendsto_sum_nat.sub (hs 0).tendsto_sum_nat).abs
  apply le_of_tendsto' ht
  intro N
  rw [←Finset.sum_sub_distrib]
  calc
    _≤∑ j∈Finset.range N,|d j y-d j 0|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ j∈Finset.range N,K*m j*Real.sqrt (dist y 0):=Finset.sum_le_sum (fun j _=>(h j).2 y hy)
    _=K*(∑ j∈Finset.range N,m j)*Real.sqrt (dist y 0):=by rw [Finset.mul_sum,Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM N) hK) (Real.sqrt_nonneg _)

end
end ScottKinetic
#print axioms ScottKinetic.infinite_density_holder_sum
