import IwaniecActualFourierLineDerivative

/-! Actual finite-dimensional Fourier phase, genuine coordinate-line
derivative, exact insertion/removal Lebesgue measure and compact-support
Fubini. This proves every coordinate Fourier derivative formula for
real Hilbert-valued compact C¹ primitives. -/
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin
variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
local notation "d" => Fin (n+1)

def actualFourierPhase (ξ x : d→ℝ) : ℝ := 2*Real.pi*(∑ j,ξ j*x j)
def actualFourierCos (f : (d→ℝ)→E) (ξ : d→ℝ) : E := ∫ x,Real.cos (actualFourierPhase ξ x) • f x
def actualFourierSin (f : (d→ℝ)→E) (ξ : d→ℝ) : E := ∫ x,Real.sin (actualFourierPhase ξ x) • f x

theorem actual_Fourier_phase_continuous (ξ : d→ℝ) : Continuous (actualFourierPhase ξ) :=
  continuous_const.mul (continuous_finset_sum _ (fun j _=>continuous_const.mul (continuous_apply j)))

theorem actual_Fourier_phase_insert (ξ : d→ℝ) (j : d) (z : Fin n→ℝ) (t : ℝ) :
    actualFourierPhase ξ (j.insertNth t z)=
      2*Real.pi*(∑ k,ξ (j.succAbove k)*z k)+(2*Real.pi*ξ j)*t := by
  unfold actualFourierPhase
  rw [Fin.sum_univ_succAbove _ j,Fin.insertNth_apply_same]
  simp_rw [Fin.insertNth_apply_succAbove]
  ring

theorem actual_Fourier_insertNth_integral (j : d) (f : (d→ℝ)→E) (hI : Integrable f) :
    (∫ x,f x)=∫ z : Fin n→ℝ,∫ t : ℝ,f (j.insertNth t z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : d=>ℝ) j
  have hMP := (measurePreserving_piFinSuccAbove (fun _ : d=>(volume:Measure ℝ)) j).symm e
  have h := hMP.integral_comp e.symm.measurableEmbedding f
  have hIf := hMP.integrable_comp_of_integrable hI
  exact h.symm.trans (integral_prod_symm (fun x=>f (e.symm x)) hIf)

theorem actual_cube_support_weight_integrable (F : C(d→ℝ,E)) (w : (d→ℝ)→ℝ)
    (c : ℝ) (hc : 0≤c) (hF : ActualCubeSupport c F) (hw : Continuous w) :
    Integrable (fun x=>w x • F x) := by
  apply (hw.smul F.continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0:d→ℝ) c)
  intro x hx
  have hn : ¬‖x‖≤c := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  rw [pi_norm_le_iff_of_nonneg hc] at hn
  push_neg at hn
  obtain ⟨j,hj⟩ := hn
  have h := hF x ⟨j,by simpa [Real.norm_eq_abs] using hj.le⟩
  rw [h,smul_zero]

theorem actual_Fourier_insertNth_shift (j : d) (z : Fin n→ℝ) (s t : ℝ) :
    j.insertNth s z=j.insertNth t z+(s-t) • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ) := by
  funext i
  by_cases hi : i=j
  · subst i
    simp [Fin.insertNth_apply_same]
  · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hi
    rw [←hk,Fin.insertNth_apply_succAbove,Pi.add_apply,Pi.smul_apply,Fin.insertNth_apply_succAbove]
    simp [Pi.single_eq_of_ne (Fin.succAbove_ne j k)]

theorem actual_Fourier_line_derivative (F : ActualEuclideanC1Test d E) (j : d) (z : Fin n→ℝ) (t : ℝ) :
    HasDerivAt (fun s=>F.value (j.insertNth s z)) (F.jet j (j.insertNth t z)) t := by
  let e := (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ)
  have h0 : HasDerivAt (fun u : ℝ=>F.value (j.insertNth t z+u • e)) (F.jet j (j.insertNth t z)) (t-t) := by
    simpa only [sub_self] using F.derivative (j.insertNth t z) j
  have hSub : HasDerivAt (fun s : ℝ=>s-t) 1 t := (hasDerivAt_id t).sub_const t
  have h := HasDerivAt.scomp (h:=fun s : ℝ=>s-t) t h0 hSub
  change HasDerivAt (fun s=>F.value (j.insertNth t z+(s-t) • e))
    ((1:ℝ) • F.jet j (j.insertNth t z)) t at h
  simp only [one_smul] at h
  have he : (fun s=>F.value (j.insertNth s z))=(fun s=>F.value (j.insertNth t z+(s-t) • e)) := by
    funext s
    rw [actual_Fourier_insertNth_shift j z s t]
  rwa [he]

theorem actual_Fourier_coordinate_derivative (F : ActualEuclideanC1Test d E) (ξ : d→ℝ)
    (c : ℝ) (hc : 0≤c) (hF : ActualCubeSupport c F.value) (hJ : ∀ j,ActualCubeSupport c (F.jet j)) (j : d) :
    actualFourierCos (F.jet j) ξ=(2*Real.pi*ξ j) • actualFourierSin F.value ξ ∧
    actualFourierSin (F.jet j) ξ= -(2*Real.pi*ξ j) • actualFourierCos F.value ξ := by
  have hCos : Continuous (fun x : d→ℝ=>Real.cos (actualFourierPhase ξ x)) := Real.continuous_cos.comp (actual_Fourier_phase_continuous ξ)
  have hSin : Continuous (fun x : d→ℝ=>Real.sin (actualFourierPhase ξ x)) := Real.continuous_sin.comp (actual_Fourier_phase_continuous ξ)
  have hCF := actual_cube_support_weight_integrable F.value _ c hc hF hCos
  have hSF := actual_cube_support_weight_integrable F.value _ c hc hF hSin
  have hCJ := actual_cube_support_weight_integrable (F.jet j) _ c hc (hJ j) hCos
  have hSJ := actual_cube_support_weight_integrable (F.jet j) _ c hc (hJ j) hSin
  have hLine (z : Fin n→ℝ) :
      (∫ t,Real.cos (actualFourierPhase ξ (j.insertNth t z)) • F.jet j (j.insertNth t z))=
        (2*Real.pi*ξ j) • (∫ t,Real.sin (actualFourierPhase ξ (j.insertNth t z)) • F.value (j.insertNth t z)) ∧
      (∫ t,Real.sin (actualFourierPhase ξ (j.insertNth t z)) • F.jet j (j.insertNth t z))=
        -(2*Real.pi*ξ j) • (∫ t,Real.cos (actualFourierPhase ξ (j.insertNth t z)) • F.value (j.insertNth t z)) := by
    have hInsert : Continuous (fun t : ℝ=>(j.insertNth t z : d→ℝ)) := by
      have he : (fun t : ℝ=>(j.insertNth t z : d→ℝ))=(fun t : ℝ=>j.insertNth (0:ℝ) z+t • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ)) := by
        funext t
        simpa only [sub_zero] using actual_Fourier_insertNth_shift j z t 0
      rw [he]
      exact (continuous_const : Continuous (fun _ : ℝ=>j.insertNth (0:ℝ) z)).add
        (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ=>(Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ))))
    have hZ (t : ℝ) (ht : c≤|t|) : F.value (j.insertNth t z)=0 ∧ F.jet j (j.insertNth t z)=0 := by
      have h : ∃ k : d,c≤|((j.insertNth t z : d→ℝ) k)| := ⟨j,by rwa [Fin.insertNth_apply_same]⟩
      exact ⟨hF _ h,hJ j _ h⟩
    simp_rw [actual_Fourier_phase_insert]
    exact actual_compact_line_trig_Fourier_derivative _ _ c _ _ hc
      (actual_Fourier_line_derivative F j z) ((F.jet j).continuous.comp hInsert) hZ
  constructor
  · unfold actualFourierCos actualFourierSin
    rw [actual_Fourier_insertNth_integral j _ hCJ,actual_Fourier_insertNth_integral j _ hSF]
    simp_rw [fun z=>(hLine z).1,integral_smul]
  · unfold actualFourierCos actualFourierSin
    rw [actual_Fourier_insertNth_integral j _ hSJ,actual_Fourier_insertNth_integral j _ hCF]
    simp_rw [fun z=>(hLine z).2,integral_smul]

#print axioms IwaniecMartin.actual_Fourier_phase_insert
#print axioms IwaniecMartin.actual_Fourier_insertNth_integral
#print axioms IwaniecMartin.actual_cube_support_weight_integrable
#print axioms IwaniecMartin.actual_Fourier_line_derivative
#print axioms IwaniecMartin.actual_Fourier_coordinate_derivative
end IwaniecMartin
