import LLLEigenspaceTensor
open MeasureTheory
open scoped BigOperators
namespace LLLCharge
noncomputable section

abbrev physicalSpinPoint := (ℝ × ℝ) × Fin 2

def squareChartMeasure (L : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 L))

instance squareChartFinite (L : ℝ) : IsFiniteMeasure (squareChartMeasure L) := by
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc 0 L)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  unfold squareChartMeasure
  infer_instance

def squareSpinMeasure (L : ℝ) : Measure physicalSpinPoint :=
  (squareChartMeasure L).prod Measure.count

instance squareSpinSigmaFinite (L : ℝ) : SigmaFinite (squareSpinMeasure L) := by
  unfold squareSpinMeasure squareChartMeasure
  infer_instance

def thetaSpinBasis (m : ℕ) (a L : ℝ) (u : spinOrb m)
    (x : physicalSpinPoint) : ℂ :=
  if u.2=x.2 then torusTheta a L (centeredResidue (M:=m+1) (u.1 : ZMod (m+1))) x.1.1 x.1.2 else 0

def thetaFourierPhase (a : ℝ) (q : ℤ × ℤ) (x : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I*((q.1:ℂ)*(a:ℂ)*(x.1:ℂ)+(q.2:ℂ)*(a:ℂ)*(x.2:ℂ)))

def physicalSpinCompression (m : ℕ) (a L : ℝ) (q : ℤ × ℤ) :
    Matrix (spinOrb m) (spinOrb m) ℂ :=
  fun u v => ∫ x, star (thetaSpinBasis m a L u x) *
    thetaFourierPhase a q x.1 * thetaSpinBasis m a L v x ∂squareSpinMeasure L

def gaussianFormScalar (a : ℝ) (q : ℤ × ℤ) : ℝ :=
  Real.exp (-(physicalRadius a q)^2/4)

theorem physicalSpinCompression_eq (m : ℕ) {a L : ℝ} (hL : 1≤L) (ha : 0<a)
    (hdual : a*L=2*Real.pi) (hgrid : ((m:ℝ)+1)*a=L) (harea : ((m:ℝ)+1)*a^2=2*Real.pi)
    (q : ℤ × ℤ)
    (hIntegrable : ∀ u v : ZMod (m+1), Integrable (fun x : ℝ × ℝ =>
        star (torusTheta a L (centeredResidue u) x.1 x.2) *
          thetaFourierPhase a q x * torusTheta a L (centeredResidue v) x.1 x.2)
        (squareChartMeasure L)) :
    physicalSpinCompression m a L q =
      ((gaussianFormScalar a q:ℝ):ℂ) • spinMatrix (n:=m) (physicalWeylMode (M:=m+1) a q) := by
  classical
  ext u v
  let f := fun x : ℝ × ℝ => star (torusTheta a L (centeredResidue (M:=m+1) (u.1 : ZMod (m+1))) x.1 x.2) *
      thetaFourierPhase a q x * torusTheta a L (centeredResidue (M:=m+1) (v.1 : ZMod (m+1))) x.1 x.2
  let g := fun s : Fin 2 => if u.2=s ∧ v.2=s then (1:ℂ) else 0
  have E (x : physicalSpinPoint) : star (thetaSpinBasis m a L u x) *
      thetaFourierPhase a q x.1 * thetaSpinBasis m a L v x = f x.1 * g x.2 := by
    by_cases h₁ : u.2=x.2 <;> by_cases h₂ : v.2=x.2 <;>
      simp [thetaSpinBasis,f,g,h₁,h₂]
  unfold physicalSpinCompression squareSpinMeasure
  simp_rw [E]
  rw [integral_prod_mul f g]
  have S : (∫ s, g s ∂Measure.count) = if u.2=v.2 then 1 else 0 := by
    rw [integral_count]
    by_cases h : u.2=v.2
    · simp [g,h]
    · have H (s : Fin 2) : g s = 0 := if_neg (fun hs => h (hs.1.trans hs.2.symm))
      simp [H,h]
  rw [S]
  by_cases huv : u.2=v.2
  · simp only [huv,if_true,mul_one,Matrix.smul_apply,smul_eq_mul,spinMatrix]
    have Hf : Integrable f (squareChartMeasure L) := hIntegrable u.1 v.1
    unfold squareChartMeasure at Hf ⊢
    rw [integral_prod f Hf]
    change thetaCompressionEntry (m+1) a L q u.1 v.1 = _
    rw [actual_torus_theta_weyl_compression hL ha hdual (by exact_mod_cast hgrid)
      (by exact_mod_cast harea)]
    congr 1
    unfold gaussianFormScalar physicalRadius
    rw [Real.sq_sqrt (by positivity),Complex.ofReal_exp]
    push_cast
    ring
  · simp [huv,spinMatrix]
theorem thetaFourierPhase_neg (a : ℝ) (q : ℤ × ℤ) (x : ℝ × ℝ) :
    thetaFourierPhase a (-q.1,-q.2) x = star (thetaFourierPhase a q x) := by
  unfold thetaFourierPhase
  change Complex.exp _ = (starRingEnd ℂ) (Complex.exp _)
  rw [← Complex.exp_conj]
  push_cast
  simp
  <;> ring

theorem physicalSpinCompression_neg (m : ℕ) (a L : ℝ) (q : ℤ × ℤ) :
    physicalSpinCompression m a L (-q.1,-q.2) =
      (physicalSpinCompression m a L q).conjTranspose := by
  ext u v
  unfold physicalSpinCompression
  rw [Matrix.conjTranspose_apply]
  change (∫ x, _ ∂squareSpinMeasure L) = (starRingEnd ℂ) (∫ x, _ ∂squareSpinMeasure L)
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [thetaFourierPhase_neg]
  simp only [← starRingEnd_apply,map_mul,Complex.conj_conj]
  ring

def physicalPairModeTest {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℝ) (q : ℤ × ℤ) (i j : I) (x : I → physicalSpinPoint) : ℂ :=
  star (thetaFourierPhase a q (x i).1) * thetaFourierPhase a q (x j).1

def oppositeModeBySlot {I : Type*} [DecidableEq I]
    (q : ℤ × ℤ) (i j k : I) : ℤ × ℤ :=
  if k=i then (-q.1,-q.2) else if k=j then q else (0,0)

theorem physicalPairModeTest_eq_prod {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℝ) (q : ℤ × ℤ) {i j : I} (hij : i≠j) (x : I → physicalSpinPoint) :
    physicalPairModeTest a q i j x =
      ∏ k, thetaFourierPhase a (oppositeModeBySlot q i j k) (x k).1 := by
  let r := oppositeModeBySlot q i j
  change _ = ∏ k, thetaFourierPhase a (r k) (x k).1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hj : j ∈ (Finset.univ : Finset I).erase i := by simp [hij.symm]
  rw [← Finset.mul_prod_erase _ _ hj]
  have HT : (∏ k ∈ ((Finset.univ : Finset I).erase i).erase j,
    thetaFourierPhase a (r k) (x k).1) = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    have H := Finset.mem_erase.mp hk
    have Hi := (Finset.mem_erase.mp H.2).1
    simp [r,oppositeModeBySlot,H.1,Hi,thetaFourierPhase]
  rw [HT,mul_one]
  simp [r,oppositeModeBySlot,hij.symm,physicalPairModeTest,thetaFourierPhase_neg]

theorem physical_pair_test_on_basis {I : Type*} [Fintype I] [DecidableEq I]
    (m : ℕ) (a L : ℝ) (q : ℤ × ℤ) {i j : I} (hij : i≠j)
    (hOne : physicalSpinCompression m a L (0,0) = 1)
    (u v : I → spinOrb m) :
    (∫ x, star (tensorWave (thetaSpinBasis m a L) u x) *
      physicalPairModeTest a q i j x * tensorWave (thetaSpinBasis m a L) v x
         ∂Measure.pi (fun _ : I => squareSpinMeasure L)) =
    ((tensorSlot (physicalSpinCompression m a L q) i).conjTranspose *
      tensorSlot (physicalSpinCompression m a L q) j) u v := by
  classical
  let r := oppositeModeBySlot q i j
  have HP (x : I → physicalSpinPoint) : physicalPairModeTest a q i j x =
      ∏ k, thetaFourierPhase a (r k) (x k).1 := physicalPairModeTest_eq_prod a q hij x
  simp_rw [HP]
  rw [physical_product_basis_matrix (squareSpinMeasure L) (thetaSpinBasis m a L)
    (fun k x => thetaFourierPhase a (r k) x.1) u v,opposite_slot_tensor _ hij]
  unfold tensorFamily
  apply Finset.prod_congr rfl
  intro k _
  change physicalSpinCompression m a L (r k) (u k) (v k) = _
  by_cases hi : k=i
  · simp [r,oppositeModeBySlot,hi,physicalSpinCompression_neg]
  · by_cases hj : k=j
    · simp [r,oppositeModeBySlot,hi,hj,hij.symm]
    · simp [r,oppositeModeBySlot,hi,hj,hOne]

theorem spin_rows_integrable (m : ℕ) (a L : ℝ) (q : ℤ × ℤ)
    (hChart : ∀ u v : ZMod (m+1), Integrable (fun x : ℝ × ℝ =>
        star (torusTheta a L (centeredResidue u) x.1 x.2) *
          thetaFourierPhase a q x * torusTheta a L (centeredResidue v) x.1 x.2)
        (squareChartMeasure L))
    (u v : spinOrb m) :
    Integrable (fun x => star (thetaSpinBasis m a L u x) *
      thetaFourierPhase a q x.1 * thetaSpinBasis m a L v x) (squareSpinMeasure L) := by
  let f := fun x : ℝ × ℝ => star (torusTheta a L (centeredResidue (M:=m+1) (u.1 : ZMod (m+1))) x.1 x.2) *
      thetaFourierPhase a q x * torusTheta a L (centeredResidue (M:=m+1) (v.1 : ZMod (m+1))) x.1 x.2
  let g := fun s : Fin 2 => if u.2=s ∧ v.2=s then (1:ℂ) else 0
  have H : Integrable g Measure.count := Integrable.of_finite
  have E (x : physicalSpinPoint) : star (thetaSpinBasis m a L u x) *
      thetaFourierPhase a q x.1 * thetaSpinBasis m a L v x = f x.1 * g x.2 := by
    by_cases h₁ : u.2=x.2 <;> by_cases h₂ : v.2=x.2 <;>
      simp [thetaSpinBasis,f,g,h₁,h₂]
  simp_rw [E]
  exact (hChart _ _).mul_prod H

theorem spin_products_integrable {I : Type*} [Fintype I] [DecidableEq I]
    (m : ℕ) (a L : ℝ) (r : I → ℤ × ℤ) (u v : I → spinOrb m)
    (hRows : ∀ q, ∀ u v : spinOrb m, Integrable (fun x =>
       star (thetaSpinBasis m a L u x) * thetaFourierPhase a q x.1 *
         thetaSpinBasis m a L v x) (squareSpinMeasure L)) :
    Integrable (fun x => star (tensorWave (thetaSpinBasis m a L) u x) *
      (∏ i, thetaFourierPhase a (r i) (x i).1) * tensorWave (thetaSpinBasis m a L) v x)
      (Measure.pi (fun _ : I => squareSpinMeasure L)) := by
  have E (x : I → physicalSpinPoint) : star (tensorWave (thetaSpinBasis m a L) u x) *
      (∏ i, thetaFourierPhase a (r i) (x i).1) * tensorWave (thetaSpinBasis m a L) v x =
      ∏ i, star (thetaSpinBasis m a L (u i) (x i)) * thetaFourierPhase a (r i) (x i).1 *
        thetaSpinBasis m a L (v i) (x i) := by
    unfold tensorWave
    simp only [← starRingEnd_apply, map_prod, Finset.prod_mul_distrib]
  simp_rw [E]
  exact Integrable.fintype_prod (μ := fun _ : I => squareSpinMeasure L)
    (fun i => hRows (r i) (u i) (v i))

end
end LLLCharge
