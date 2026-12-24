import LiebActualChamberSignSmoothTests

/-! Simultaneous gluing across a finite collection of physical linear
chamber walls, with the literal sign of their product. The intermediate
signed function retains all other wall quotient budgets; no separate
chamberwise convergence or compatibility theorem is assumed. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace LiebFiniteSpinSewing
noncomputable section
set_option maxHeartbeats 1800000

theorem actual_wall_sign_product {ι : Type*} (A : Finset ι) (x : ι→ℝ) :
    literalWallSign (∏ i∈A,x i)=∏ i∈A,literalWallSign (x i) := by
  classical
  unfold literalWallSign
  simp_rw [←Real.norm_eq_abs]
  rw [norm_prod,Finset.prod_div_distrib]

theorem actual_finite_chamber_sign_smooth_gluing
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {d : ℕ} (e : Fin d→E) (L : ι→E→L[ℝ]ℝ) (A : Finset ι)
    (V : E→ℝ) (W : Fin d→E→ℝ) (hV : Measurable V) (hW : ∀ j,Measurable (W j))
    (hVI : Integrable (fun x=>(V x)^2) μ) (hWI : ∀ j,Integrable (fun x=>(W j x)^2) μ)
    (hRatio : ∀ i,Integrable (fun x=>(V x/L i x)^2) μ)
    (hZero : ∀ i,∀ᵐ x ∂μ,L i x=0→V x=0)
    (hWZero : ∀ i j,∀ᵐ x ∂μ,L i x=0→W j x=0)
    (hWeak : ActualScalarWeakPair μ (fun (φ : ActualScalarSmoothTest E)=>φ.value)
      (fun j φ x=>fderiv ℝ φ.value x (e j)) V W)
    (ε : ℕ→ℝ) (hε : ∀ n,0<ε n) (hεL : Tendsto ε atTop (𝓝 0)) :
    let v (x : E) := literalWallSign (∏ i∈A,L i x)*V x
    let w (j : Fin d) (x : E) := literalWallSign (∏ i∈A,L i x)*W j x
    MemLp v 2 μ ∧ (∀ j,MemLp (w j) 2 μ) ∧
    ActualScalarWeakPair μ (fun (φ : ActualScalarSmoothTest E)=>φ.value)
      (fun j φ x=>fderiv ℝ φ.value x (e j)) v w ∧
    (∫ x,(v x)^2 ∂μ)=∫ x,(V x)^2 ∂μ ∧
    (∀ j,(∫ x,(w j x)^2 ∂μ)=∫ x,(W j x)^2 ∂μ) := by
  classical
  simp_rw [actual_wall_sign_product]
  let S (A : Finset ι) (x : E) := ∏ i∈A,literalWallSign (L i x)
  have hSM (A : Finset ι) : Measurable (S A) := by
    induction A using Finset.induction_on with
    | empty => simpa [S] using (measurable_const : Measurable (fun _ : E=>(1:ℝ)))
    | @insert a A ha ih =>
      have hM : Measurable (fun x=>literalWallSign (L a x)) :=
        (L a).continuous.measurable.div (continuous_abs.measurable.comp (L a).continuous.measurable)
      simpa only [S,Finset.prod_insert ha] using hM.mul ih
  have hSB (A : Finset ι) (x : E) : |S A x|≤1 := by
    unfold S
    rw [←Real.norm_eq_abs,norm_prod]
    simp_rw [Real.norm_eq_abs]
    calc
      _ ≤ ∏ _i∈A,(1:ℝ) := Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun i _=>actual_wall_sign_bound (L i x))
      _ = _ := Finset.prod_const_one
  have hVlp : MemLp V 2 μ := (memLp_two_iff_integrable_sq hV.aestronglyMeasurable).mpr hVI
  have hWlp (j) : MemLp (W j) 2 μ := (memLp_two_iff_integrable_sq (hW j).aestronglyMeasurable).mpr (hWI j)
  change MemLp (fun x=>S A x*V x) 2 μ ∧
    (∀ j,MemLp (fun x=>S A x*W j x) 2 μ) ∧
    ActualScalarWeakPair μ (fun (φ : ActualScalarSmoothTest E)=>φ.value)
      (fun j φ x=>fderiv ℝ φ.value x (e j)) (fun x=>S A x*V x) (fun j x=>S A x*W j x) ∧
    (∫ x,(S A x*V x)^2 ∂μ)=∫ x,(V x)^2 ∂μ ∧
    (∀ j,(∫ x,(S A x*W j x)^2 ∂μ)=∫ x,(W j x)^2 ∂μ)
  induction A using Finset.induction_on with
  | empty =>
    simp only [S,Finset.prod_empty,one_mul]
    exact ⟨hVlp,hWlp,hWeak,True.intro,fun j=>True.intro⟩
  | @insert a A ha ih =>
    obtain ⟨hVA,hWA,hWeakA,hEnergyA,hEnergyWA⟩ := ih
    let VA (x : E) := S A x*V x
    let WA (j : Fin d) (x : E) := S A x*W j x
    have hVAM : Measurable VA := (hSM A).mul hV
    have hWAM (j) : Measurable (WA j) := (hSM A).mul (hW j)
    have hVAI : Integrable (fun x=>(VA x)^2) μ := (memLp_two_iff_integrable_sq hVAM.aestronglyMeasurable).mp hVA
    have hWAI (j) : Integrable (fun x=>(WA j x)^2) μ :=
      (memLp_two_iff_integrable_sq (hWAM j).aestronglyMeasurable).mp (hWA j)
    have hRatioA : Integrable (fun x=>(VA x/L a x)^2) μ := by
      apply (hRatio a).mono' (((hVAM.div (L a).continuous.measurable).pow_const 2).aestronglyMeasurable)
      filter_upwards [] with x
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have he : VA x/L a x=S A x*(V x/L a x) := by unfold VA; ring
      rw [he,mul_pow]
      have hs : (S A x)^2≤1 := by simpa using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hSB A x)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (sq_nonneg (V x/L a x))
    have hZeroA : ∀ᵐ x ∂μ,L a x=0→VA x=0 := by
      filter_upwards [hZero a] with x hx hh
      simp [VA,hx hh]
    have hWZeroA (j) : ∀ᵐ x ∂μ,L a x=0→WA j x=0 := by
      filter_upwards [hWZero a j] with x hx hh
      simp [WA,hx hh]
    have hh := actual_smooth_test_wall_sign_gluing μ e (L a) VA WA hVAM hWAM hVAI hWAI hRatioA hZeroA hWZeroA
      hWeakA ε hε hεL
    have hEqV (x : E) : literalWallSign (L a x)*VA x=S (insert a A) x*V x := by
      simp only [S,VA,Finset.prod_insert ha,mul_assoc]
    have hEqW (j : Fin d) (x : E) : literalWallSign (L a x)*WA j x=S (insert a A) x*W j x := by
      simp only [S,WA,Finset.prod_insert ha,mul_assoc]
    dsimp only at hh
    simp_rw [hEqV,hEqW] at hh
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1.trans hEnergyA,
      fun j=>(hh.2.2.2.2 j).trans (hEnergyWA j)⟩

#print axioms actual_wall_sign_product
#print axioms actual_finite_chamber_sign_smooth_gluing
end
end LiebFiniteSpinSewing
