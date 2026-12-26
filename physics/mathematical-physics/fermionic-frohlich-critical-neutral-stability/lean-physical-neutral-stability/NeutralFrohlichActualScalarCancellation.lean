import NeutralFrohlichActualShortProfileScaling

/-! Eq. (4.2) on actual real-space fields: all pair Coulomb terms
cancel exactly before estimating individual short-profile self costs.
The real-space Coulomb convolution and radial unit profile construction
are named independent physical inputs here. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def fieldSum (v : ι→PhysSpace→ℝ) (y : PhysSpace) : ℝ :=
  ∑ i,v i y

def fieldScalar (L s : ι→PhysSpace→ℝ) : ℝ :=
  (∫ y,(fieldSum L y)^2)+2*∑ i,∫ y,s i y*fieldSum L y

def selfFieldScalar (L s : ι→PhysSpace→ℝ) (i : ι) : ℝ :=
  (∫ y,(L i y)^2)+2*(∫ y,s i y*L i y)

def mixedFieldPair (L s : ι→PhysSpace→ℝ) (i j : ι) (y : PhysSpace) : ℝ :=
  L i y*L j y+s i y*L j y+s j y*L i y

theorem actual_scalar_double_integral (L s : ι→PhysSpace→ℝ)
    (hLL : ∀ i j, Integrable (fun y=>L i y*L j y) volume)
    (hSL : ∀ i j, Integrable (fun y=>s i y*L j y) volume) :
    fieldScalar L s=∑ i,∑ j,∫ y,mixedFieldPair L s i j y := by
  have hSq : (fun y=>(fieldSum L y)^2) = fun y=>∑ i,∑ j,L i y*L j y := by
    funext y
    unfold fieldSum
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hCross (i : ι) : (fun y=>s i y*fieldSum L y) = fun y=>∑ j,s i y*L j y := by
    funext y
    unfold fieldSum
    exact Finset.mul_sum _ _ _
  have hMix (i j : ι) : (∫ y,mixedFieldPair L s i j y) =
      (∫ y,L i y*L j y)+(∫ y,s i y*L j y)+(∫ y,s j y*L i y) := by
    unfold mixedFieldPair
    exact integral_add ((hLL i j).add (hSL i j)) (hSL j i) |>.trans (by simp only [Pi.add_apply]; rw [integral_add (hLL i j) (hSL i j)])
  unfold fieldScalar
  rw [hSq,integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hLL i j))]
  simp_rw [integral_finset_sum _ (fun j _=>hLL _ j),hCross]
  simp_rw [integral_finset_sum _ (fun j _=>hSL _ j)]
  simp_rw [hMix,Finset.sum_add_distrib]
  rw [show (∑ i,∑ j,∫ y,s j y*L i y)=(∑ i,∑ j,∫ y,s i y*L j y) from Finset.sum_comm]
  ring

theorem actual_scalar_mixed_diagonal (L s : ι→PhysSpace→ℝ)
    (hLL : ∀ i j, Integrable (fun y=>L i y*L j y) volume)
    (hSL : ∀ i j, Integrable (fun y=>s i y*L j y) volume) (i : ι) :
    (∫ y,mixedFieldPair L s i i y)=selfFieldScalar L s i := by
  unfold mixedFieldPair selfFieldScalar
  calc
    _ = (∫ y,((fun a=>L i a*L i a)+(fun a=>s i a*L i a)) y)+(∫ y,s i y*L i y) :=
      integral_add ((hLL i i).add (hSL i i)) (hSL i i)
    _ = _ := by
      simp only [Pi.add_apply]
      rw [integral_add (hLL i i) (hSL i i)]
      simp_rw [pow_two]
      ring

theorem actual_exact_scalar_pair_cancellation (L s v : ι→PhysSpace→ℝ)
    (hLL : ∀ i j, Integrable (fun y=>L i y*L j y) volume)
    (hSL : ∀ i j, Integrable (fun y=>s i y*L j y) volume)
    (hv : ∀ i y,v i y=L i y+s i y)
    (hs : ∀ i j,i≠j→∀ y,s i y*s j y=0)
    (x : ι→PhysSpace)
    (hCoulomb : ∀ i j,i≠j→(∫ y,v i y*v j y)=(dist (x i) (x j))⁻¹) :
    fieldScalar L s = (∑ i,selfFieldScalar L s i)+
      ∑ i,∑ j ∈ (Finset.univ.erase i),(dist (x i) (x j))⁻¹ := by
  rw [actual_scalar_double_integral L s hLL hSL]
  have he (i : ι) :
    (∑ j,∫ y,mixedFieldPair L s i j y) =
      selfFieldScalar L s i+∑ j ∈ (Finset.univ.erase i),(dist (x i) (x j))⁻¹ := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),actual_scalar_mixed_diagonal L s hLL hSL i]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hij := (Finset.mem_erase.mp hj).1.symm
    rw [←hCoulomb i j hij]
    apply integral_congr_ae
    exact Eventually.of_forall fun y=>by
      change mixedFieldPair L s i j y = v i y*v j y
      unfold mixedFieldPair
      rw [hv i,hv j]
      nlinarith only [hs i j hij y]
  simp_rw [he,Finset.sum_add_distrib]

theorem actual_scalar_neutral_remainder (L s v : ι→PhysSpace→ℝ)
    (hLL : ∀ i j, Integrable (fun y=>L i y*L j y) volume)
    (hSL : ∀ i j, Integrable (fun y=>s i y*L j y) volume)
    (hv : ∀ i y,v i y=L i y+s i y)
    (hs : ∀ i j,i≠j→∀ y,s i y*s j y=0)
    (x : ι→PhysSpace)
    (hCoulomb : ∀ i j,i≠j→(∫ y,v i y*v j y)=(dist (x i) (x j))⁻¹)
    (α : ℝ) :
    α*(∑ i,∑ j ∈ (Finset.univ.erase i),(dist (x i) (x j))⁻¹)-α*fieldScalar L s =
      -α*∑ i,selfFieldScalar L s i := by
  rw [actual_exact_scalar_pair_cancellation L s v hLL hSL hv hs x hCoulomb]
  ring

theorem scaled_self_field_scalar (R : ℝ) (hR:0<R)
    (L s : PhysSpace→ℝ) (x : PhysSpace) :
    (∫ y,(scaledShortProfile R ((R⁻¹)^2) L x y)^2)+
      2*(∫ y,scaledShortProfile R ((R⁻¹)^2) s x y*scaledShortProfile R ((R⁻¹)^2) L x y) =
      R⁻¹*((∫ y,(L y)^2)+2*(∫ y,s y*L y)) := by
  have h := actual_short_L_sq_scale R hR L x
  simp only [Real.norm_eq_abs,sq_abs] at h
  rw [h,actual_short_self_pair_scale R hR s L x]
  ring

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_scalar_double_integral
#print axioms NeutralFrohlichGram.actual_scalar_mixed_diagonal
#print axioms NeutralFrohlichGram.actual_exact_scalar_pair_cancellation
#print axioms NeutralFrohlichGram.actual_scalar_neutral_remainder
#print axioms NeutralFrohlichGram.scaled_self_field_scalar
