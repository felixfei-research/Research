import LondonActualBlobDilation

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Metric Set
open scoped BigOperators
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S K:Type*} [Fintype S] [DecidableEq S] [Fintype K]

theorem actual_london_quarter_balls_disjoint (y:S→E)(s:S→ℝ)(hs:∀i,0<s i)
    (hSep:∀i j,i≠j→s i≤dist (y i) (y j)):
    ∀i j,i≠j→Disjoint (ball (y i) (s i/4)) (ball (y j) (s j/4)):=by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro x hi hj
  have H:=dist_triangle (y i) x (y j)
  rw [dist_comm (y i) x] at H
  have A:=mem_ball.mp hi
  have B:=mem_ball.mp hj
  have h1:=hSep i j hij
  have h2:=hSep j i hij.symm
  rw [dist_comm] at h2
  linarith only [H,A,B,h1,h2,hs i]

def londonDipoleField (ζ:E→ℝ)(y:S→E)(s:S→ℝ)(p:S×K→ℝ)(x:E)(k:K):ℝ:=
  ∑ i,p (i,k)*londonBlob ζ (y i) (s i/4) x

theorem actual_london_field_sq_pointwise (ζ:E→ℝ)(y:S→E)(s:S→ℝ)(p:S×K→ℝ)
    (hs:∀i,0<s i)(hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hζ:∀z,1≤‖z‖→ζ z=0)(x:E)(k:K):
    (londonDipoleField ζ y s p x k)^2=∑i,(p (i,k))^2*(londonBlob ζ (y i) (s i/4) x)^2:=by
  unfold londonDipoleField
  have hp(i:S)(hi:x∉ball (y i) (s i/4)):londonBlob ζ (y i) (s i/4) x=0:=
    actual_london_blob_support ζ (y i) (div_pos (hs i) (by norm_num)) hζ x hi
  by_cases h:∃i,x∈ball (y i) (s i/4)
  · obtain ⟨i,hi⟩:=h
    have ho(j:S)(hj:j≠i):londonBlob ζ (y j) (s j/4) x=0:=
      hp j (fun hx=>Set.disjoint_left.mp (actual_london_quarter_balls_disjoint y s hs hSep j i hj) hx hi)
    rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
    · ring
    · intro j _ hj;simp [ho j hj]
    · simp
    · intro j _ hj;simp [ho j hj]
    · simp
  · have ho(i:S):londonBlob ζ (y i) (s i/4) x=0:=hp i (fun hi=>h ⟨i,hi⟩)
    simp [ho]

theorem actual_london_field_square_integrable (ζ:E→ℝ)(y:S→E)(s:S→ℝ)(p:S×K→ℝ)
    (hs:∀i,0<s i)(hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hζ:∀z,1≤‖z‖→ζ z=0)(hInt:Integrable (fun x=>(ζ x)^2) μ)(k:K):
    Integrable (fun x=>(londonDipoleField ζ y s p x k)^2) μ:=by
  simp_rw [actual_london_field_sq_pointwise ζ y s p hs hSep hζ]
  exact integrable_finset_sum _ (fun i _=>
    (actual_london_blob_square_integrable μ ζ (y i) (div_pos (hs i) (by norm_num)) hInt).const_mul _)

theorem actual_london_field_square (hDim:Module.finrank ℝ E=3)
    (ζ:E→ℝ)(y:S→E)(s:S→ℝ)(p:S×K→ℝ)
    (hs:∀i,0<s i)(hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hζ:∀z,1≤‖z‖→ζ z=0)(hInt:Integrable (fun x=>(ζ x)^2) μ)(k:K):
    ∫ x,(londonDipoleField ζ y s p x k)^2 ∂μ=
      (64*(∫ x,(ζ x)^2 ∂μ))*∑i,(s i^3)⁻¹*(p (i,k))^2:=by
  simp_rw [actual_london_field_sq_pointwise ζ y s p hs hSep hζ]
  rw [integral_finset_sum _ (fun i _=>
    (actual_london_blob_square_integrable μ ζ (y i) (div_pos (hs i) (by norm_num)) hInt).const_mul _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,actual_london_blob_square μ hDim ζ (y i) (div_pos (hs i) (by norm_num))]
  field_simp [(hs i).ne']
  <;> ring

/-- Literal disjoint translated 3D blob vector field gives the exact
weighted square, uniformly in the finite number of centers. -/
theorem actual_london_vector_field_weight (hDim:Module.finrank ℝ E=3)
    (ζ:E→ℝ)(y:S→E)(s:S→ℝ)(p:S×K→ℝ)
    (hs:∀i,0<s i)(hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hζ:∀z,1≤‖z‖→ζ z=0)(hInt:Integrable (fun x=>(ζ x)^2) μ):
    (∑k,∫ x,(londonDipoleField ζ y s p x k)^2 ∂μ)=
      (64*(∫ x,(ζ x)^2 ∂μ))*weightedSq (fun u:S×K=>(s u.1^3)⁻¹) p:=by
  simp_rw [actual_london_field_square μ hDim ζ y s p hs hSep hζ hInt]
  rw [←Finset.mul_sum]
  unfold weightedSq
  rw [Fintype.sum_prod_type,Finset.sum_comm]

#print axioms actual_london_quarter_balls_disjoint
#print axioms actual_london_field_sq_pointwise
#print axioms actual_london_field_square_integrable
#print axioms actual_london_field_square
#print axioms actual_london_vector_field_weight
end
end LondonLower
