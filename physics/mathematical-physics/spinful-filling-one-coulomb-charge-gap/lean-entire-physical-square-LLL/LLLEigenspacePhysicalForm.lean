import LLLEigenspaceSpin
open MeasureTheory Filter
open scoped BigOperators Topology
namespace LLLCharge
noncomputable section

/-- The uncompressed zero-mean Coulomb Fourier weight; the Gaussian is not
inserted into this definition, but arises from projecting two distinct slots. -/
def bareCoulombWeight (a : ℝ) (q : ℤ × ℤ) : ℝ :=
  if q=0 then 0 else 2*Real.pi/physicalRadius a q

def projectedCoulombMode {I : Type} [Fintype I] [DecidableEq I] (a L : ℝ)
    (q : ℤ × ℤ) (f : (I → physicalSpinPoint) → ℂ) : ℝ :=
  bareCoulombWeight a q *
    ∑ i, ∑ j ∈ Finset.univ.erase i,
      (∫ x, star (f x) * physicalPairModeTest a q i j x * f x
         ∂Measure.pi (fun _ : I => squareSpinMeasure L)).re

/-- Physical projected interaction computed from the original Fourier cutoffs,
on actual spatial wavefunctions. Convergence in the sector is a separate
result, not built into a hypothesis. -/
def actualPairFourierCutoff {I : Type} [Fintype I] [DecidableEq I] (a L : ℝ)
    (Q : Finset (ℤ × ℤ)) (f : (I → physicalSpinPoint) → ℂ) : ℝ :=
  (∑ q ∈ Q, projectedCoulombMode a L q f)/(2*L^2)

def physicalSquareFourierEnergy {I : Type} [Fintype I] [DecidableEq I] (a L : ℝ)
    (f : (I → physicalSpinPoint) → ℂ) : ℝ :=
  (∑' q, projectedCoulombMode a L q f)/(2*L^2)

theorem Gaussian_squared_bare_eq (a : ℝ) (q : ℤ × ℤ) :
    bareCoulombWeight a q * (gaussianFormScalar a q)^2 =
      if q=0 then 0 else coulombWeight (physicalRadius a q) := by
  by_cases h : q=0
  · simp [bareCoulombWeight,h]
  · simp only [bareCoulombWeight,if_neg h,gaussianFormScalar,coulombWeight,pow_two]
    rw [← Real.exp_add]
    congr 2
    ring

theorem finitePair_sum_matrix {A B : Type*} [Fintype A]
    (c : A → ℂ) (S : Finset B) (F : B → Matrix A A ℂ) :
    finitePair c ((∑ b ∈ S, F b).mulVec c) =
      ∑ b ∈ S, finitePair c ((F b).mulVec c) := by
  unfold finitePair
  rw [Matrix.sum_mulVec]
  simp_rw [Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

theorem finitePair_smul_matrix {A : Type*} [Fintype A] (c : A → ℂ)
    (s : ℂ) (H : Matrix A A ℂ) :
    finitePair c ((s • H).mulVec c) = s * finitePair c (H.mulVec c) := by
  unfold finitePair Matrix.mulVec dotProduct
  simp_rw [Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  congr 1
  funext u
  congr 1
  funext v
  ring

theorem physical_projected_mode_actual {m : ℕ} {I : Type}
    [Fintype I] [DecidableEq I] (a L : ℝ) (q : ℤ × ℤ)
    (c : (I → spinOrb m) → ℂ)
    (hOne : physicalSpinCompression m a L (0,0) = 1)
    (hComp : physicalSpinCompression m a L q =
        ((gaussianFormScalar a q:ℝ):ℂ) • spinMatrix (n:=m) (physicalWeylMode (M:=m+1) a q))
    (hInt : ∀ i j : I, i ≠ j → ∀ u v : I → spinOrb m,
      Integrable (fun x => star (tensorWave (thetaSpinBasis m a L) u x) *
        physicalPairModeTest a q i j x * tensorWave (thetaSpinBasis m a L) v x)
        (Measure.pi (fun _ : I => squareSpinMeasure L))) :
    projectedCoulombMode a L q (tensorSynthesis (thetaSpinBasis m a L) c) =
      if q=0 then 0 else coulombWeight (physicalRadius a q) *
        (finitePair c ((distinctPairMode (m:=m) (I:=I) a q).mulVec c)).re := by
  classical
  let g := gaussianFormScalar a q
  let C := spinMatrix (n:=m) (physicalWeylMode (M:=m+1) a q)
  have E (i j : I) (hij : i≠j) :
    (∫ x, star (tensorSynthesis (thetaSpinBasis m a L) c x) *
      physicalPairModeTest a q i j x * tensorSynthesis (thetaSpinBasis m a L) c x
      ∂Measure.pi (fun _ : I => squareSpinMeasure L)) =
      ((g^2:ℝ):ℂ) * finitePair c
        (((tensorSlot C i).conjTranspose * tensorSlot C j).mulVec c) := by
    rw [tensorSynthesis_expectation _ _ _ _ (hInt i j hij)]
    have H : (fun u v => ∫ x, star (tensorWave (thetaSpinBasis m a L) u x) *
        physicalPairModeTest a q i j x * tensorWave (thetaSpinBasis m a L) v x
        ∂Measure.pi (fun _ : I => squareSpinMeasure L)) =
        (tensorSlot (physicalSpinCompression m a L q) i).conjTranspose *
          tensorSlot (physicalSpinCompression m a L q) j := by
      funext u v
      exact physical_pair_test_on_basis m a L q hij hOne u v
    rw [H,hComp,tensor_scaled_opposite_pair _ _ hij,finitePair_smul_matrix]
  unfold projectedCoulombMode
  have P : (∑ i, ∑ j ∈ Finset.univ.erase i,
      (∫ x, star (tensorSynthesis (thetaSpinBasis m a L) c x) *
        physicalPairModeTest a q i j x * tensorSynthesis (thetaSpinBasis m a L) c x
        ∂Measure.pi (fun _ : I => squareSpinMeasure L)).re) =
      g^2 * (finitePair c ((distinctPairMode (m:=m) (I:=I) a q).mulVec c)).re := by
    unfold distinctPairMode
    simp_rw [finitePair_sum_matrix,Complex.re_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    rw [E i j (Finset.mem_erase.mp hj).1.symm,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] <;> rfl
  rw [P,← mul_assoc,Gaussian_squared_bare_eq]
  split <;> simp_all

theorem physicalSquareFourierEnergy_of_mode_identity {m : ℕ} {I : Type}
    [Fintype I] [DecidableEq I] {a L : ℝ} (ha : 0<a)
    (hgrid : ((m:ℝ)+1)*a=L)
    (harea : ((m:ℝ)+1)*a^2=2*Real.pi)
    (c : (I → spinOrb m) → ℂ)
    (hf : ∀ q, projectedCoulombMode a L q (tensorSynthesis (thetaSpinBasis m a L) c) =
      if q=0 then 0 else coulombWeight (physicalRadius a q) *
        (finitePair c ((distinctPairMode (m:=m) (I:=I) a q).mulVec c)).re) :
    physicalSquareFourierEnergy a L (tensorSynthesis (thetaSpinBasis m a L) c) =
      physicalPairFourierEnergy (m:=m) (I:=I) a c := by
  rw [physical_fourier_pair_eq_distinct_expectations (m:=m) (I:=I) ha]
  unfold physicalSquareFourierEnergy
  simp only [hf]
  have hL2 : L^2=2*Real.pi*((m:ℝ)+1) := by
    rw [← hgrid]
    linear_combination ((m:ℝ)+1)*harea
  rw [hL2]
  congr 1
  ring

/-- The compressed spatial form on every finite superposition of the exact
basis factors.  Here the input identities are the one-particle chart and
ordinary integrability of bounded Fourier tests, not the pair form. -/
theorem physicalSquareFourierEnergy_synthesis {m : ℕ} {I : Type}
    [Fintype I] [DecidableEq I] {a L : ℝ} (ha : 0<a)
    (hgrid : ((m:ℝ)+1)*a=L) (harea : ((m:ℝ)+1)*a^2=2*Real.pi)
    (c : (I → spinOrb m) → ℂ)
    (hOne : physicalSpinCompression m a L (0,0) = 1)
    (hComp : ∀ q, physicalSpinCompression m a L q =
        ((gaussianFormScalar a q:ℝ):ℂ) • spinMatrix (n:=m) (physicalWeylMode (M:=m+1) a q))
    (hInt : ∀ q (i j : I), i ≠ j → ∀ u v : I → spinOrb m,
      Integrable (fun x => star (tensorWave (thetaSpinBasis m a L) u x) *
        physicalPairModeTest a q i j x * tensorWave (thetaSpinBasis m a L) v x)
        (Measure.pi (fun _ : I => squareSpinMeasure L))) :
    physicalSquareFourierEnergy a L (tensorSynthesis (thetaSpinBasis m a L) c) =
      physicalPairFourierEnergy (m:=m) (I:=I) a c := by
  apply physicalSquareFourierEnergy_of_mode_identity (m:=m) (I:=I) ha hgrid harea
  intro q
  exact physical_projected_mode_actual a L q c hOne (hComp q) (hInt q)

theorem actual_normalized_synthesis_squaredNorm {I : Type} [Fintype I] [DecidableEq I]
    (m : ℕ) (a L : ℝ) (c : (I → spinOrb m) → ℂ)
    (hOne : physicalSpinCompression m a L (0,0) = 1)
    (hInt : ∀ u v : I → spinOrb m, Integrable (fun x =>
      star (tensorWave (thetaSpinBasis m a L) u x) *
        tensorWave (thetaSpinBasis m a L) v x)
        (Measure.pi (fun _ : I => squareSpinMeasure L))) :
    (∫ x, ‖tensorSynthesis (thetaSpinBasis m a L) c x‖^2
      ∂Measure.pi (fun _ : I => squareSpinMeasure L)) = ∑ u, ‖c u‖^2 := by
  classical
  let μ := Measure.pi (fun _ : I => squareSpinMeasure L)
  let φ := thetaSpinBasis m a L
  have H := tensorSynthesis_expectation μ φ (fun _ => (1:ℂ)) c
    (by simpa using hInt)
  simp only [mul_one] at H
  have M : (fun u v => ∫ x, star (tensorWave φ u x) * tensorWave φ v x ∂μ) =
      (1 : Matrix (I → spinOrb m) (I → spinOrb m) ℂ) := by
    funext u v
    have E := physical_product_basis_matrix (squareSpinMeasure L) φ (fun _ _ => (1:ℂ)) u v
    simp only [Finset.prod_const_one,mul_one] at E
    rw [E]
    have K (i : I) : (∫ x, star (φ (u i) x) * φ (v i) x ∂squareSpinMeasure L) =
        physicalSpinCompression m a L (0,0) (u i) (v i) := by
      simp [physicalSpinCompression,thetaFourierPhase,φ]
    simp_rw [K,hOne]
    exact congrFun (congrFun (tensorFamily_one (I:=I) (O:=spinOrb m)) u) v
  rw [M,Matrix.one_mulVec,finitePair_self] at H
  have E (x : I → physicalSpinPoint) : star (tensorSynthesis φ c x) * tensorSynthesis φ c x =
      ((‖tensorSynthesis φ c x‖^2:ℝ):ℂ) := by
    rw [← starRingEnd_apply,mul_comm,Complex.mul_conj,Complex.sq_norm]
  simp_rw [E,integral_complex_ofReal] at H
  exact Complex.ofReal_injective H

/-- Absolute summability, not just an equality of total-sum operations:
the physical spatial cutoffs converge in each normalized sector. -/
theorem compressed_pair_modes_summable {m : ℕ} {I : Type}
    [Fintype I] [DecidableEq I] {a : ℝ} (ha : 0<a)
    (c : (I → spinOrb m) → ℂ) :
    Summable (fun q : ℤ × ℤ => if q=0 then 0 else
      coulombWeight (physicalRadius a q) * (finitePair c ((distinctPairMode (m:=m) (I:=I) a q).mulVec c)).re) := by
  classical
  let R := ∑ x : I → spinOrb m,
    ((∑ b : Fin (m+1) × Fin (m+1), ‖spinDensityMode b c x‖^2) +
       (Fintype.card I:ℝ)*‖c x‖^2)
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
    ((coulomb_lattice_summability ha).mul_right R)
  have hw : 0≤coulombWeight (physicalRadius a q) := by
    unfold coulombWeight physicalRadius
    positivity
  by_cases hq : q=0
  · simp only [if_pos hq,norm_zero]
    exact mul_nonneg hw (by unfold R; positivity)
  · simp only [if_neg hq,Real.norm_eq_abs,abs_mul,abs_of_nonneg hw,
      distinct_pair_mode_expectation,Complex.ofReal_re]
    refine mul_le_mul_of_nonneg_left ?_ hw
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold R
    apply Finset.sum_le_sum
    intro x _
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity),physicalDensityMode_norm]
    refine add_le_add_right (Finset.single_le_sum
       (f := fun b : Fin (m+1) × Fin (m+1) => ‖spinDensityMode b c x‖^2)
       (fun b _ => sq_nonneg _) (Finset.mem_univ (classOfMode (m+1) q))) _

theorem actual_spatial_cutoffs_converge {m : ℕ} {I : Type}
    [Fintype I] [DecidableEq I] {a L : ℝ} (ha : 0<a) (f : (I → physicalSpinPoint) → ℂ)
    (c : (I → spinOrb m) → ℂ)
    (hf : ∀ q, projectedCoulombMode a L q f = if q=0 then 0 else
      coulombWeight (physicalRadius a q) * (finitePair c ((distinctPairMode (m:=m) (I:=I) a q).mulVec c)).re) :
    Tendsto (fun S => actualPairFourierCutoff a L S f) atTop
      (nhds (physicalSquareFourierEnergy a L f)) := by
  have hs : Summable (fun q => projectedCoulombMode a L q f) := by
    simp_rw [hf]
    exact compressed_pair_modes_summable (m:=m) (I:=I) ha c
  exact (show Tendsto (fun S : Finset (ℤ × ℤ) => ∑ q ∈ S, projectedCoulombMode a L q f)
      atTop (nhds (∑' q, projectedCoulombMode a L q f)) from hs.hasSum).div_const (2*L^2)

/-- Ordinary one-particle square-integrability/Haar chart interface for the
exact Périce torus states. No compressed matrix identities are assumed. -/
def squareChartRows (m : ℕ) (a L : ℝ) : Prop :=
  ∀ (q : ℤ × ℤ) (u v : ZMod (m+1)), Integrable (fun x : ℝ × ℝ =>
        star (torusTheta a L (centeredResidue u) x.1 x.2) *
          thetaFourierPhase a q x * torusTheta a L (centeredResidue v) x.1 x.2)
        (squareChartMeasure L)

theorem physicalSpinCompression_zero (m : ℕ) {a L : ℝ}
    (hL : 1≤L) (ha : 0<a) (hdual : a*L=2*Real.pi)
    (hgrid : ((m:ℝ)+1)*a=L) (harea : ((m:ℝ)+1)*a^2=2*Real.pi)
    (hChart : squareChartRows m a L) :
    physicalSpinCompression m a L (0,0) = 1 := by
  rw [physicalSpinCompression_eq m hL ha hdual hgrid harea (0,0) (hChart (0,0))]
  have H : physicalWeylMode (M:=m+1) a (0,0) = 1 := by
    ext i j
    simp [physicalWeylMode,residueMagneticWeyl,midpointAliasPhase,residueClock,Matrix.one_apply,eq_comm]
  rw [H,spinMatrix_one]
  simp [gaussianFormScalar,physicalRadius]

theorem actual_spatial_fourier_chart {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {a L : ℝ} (hL : 1≤L) (ha : 0<a) (hdual : a*L=2*Real.pi)
    (hgrid : ((m:ℝ)+1)*a=L) (harea : ((m:ℝ)+1)*a^2=2*Real.pi)
    (hChart : squareChartRows m a L) (c : (I → spinOrb m) → ℂ) :
    let f := tensorSynthesis (thetaSpinBasis m a L) c
    physicalSquareFourierEnergy a L f = physicalPairFourierEnergy (m:=m) (I:=I) a c ∧
    Tendsto (fun S => actualPairFourierCutoff a L S f) atTop (nhds (physicalPairFourierEnergy (m:=m) (I:=I) a c)) ∧
    (∫ x, ‖f x‖^2 ∂Measure.pi (fun _ : I => squareSpinMeasure L)) = ∑ u, ‖c u‖^2 := by
  intro f
  have hComp := fun q => physicalSpinCompression_eq m hL ha hdual hgrid harea q (hChart q)
  have hOne := physicalSpinCompression_zero m hL ha hdual hgrid harea hChart
  have hRows := fun q => spin_rows_integrable m a L q (hChart q)
  have hF := fun (q : ℤ × ℤ) => physical_projected_mode_actual a L q c hOne (hComp q)
    (fun (i j : I) hij u v => by
      simp_rw [physicalPairModeTest_eq_prod a q hij]
      exact spin_products_integrable m a L (oppositeModeBySlot q i j) u v hRows)
  have E := physicalSquareFourierEnergy_of_mode_identity (m:=m) (I:=I) ha hgrid harea c hF
  refine ⟨E,?_,?_⟩
  · rw [← E]
    exact actual_spatial_cutoffs_converge ha f c hF
  · apply actual_normalized_synthesis_squaredNorm m a L c hOne
    intro u v
    simpa [thetaFourierPhase] using
      spin_products_integrable m a L (fun _ => (0,0)) u v hRows

end
end LLLCharge
