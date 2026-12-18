import MZFilteredGraphHistoryTransformDraft
import MZFilteredAmbientLaplaceDraft
import MZContourTimeJetDraft

open MeasureTheory Set Filter
noncomputable section
namespace MZResidue
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def CausalContourAdmissible (b : ℝ) (V : ℂ → F) : Prop :=
  (∀ z,b≤z.re → AnalyticAt ℂ V z) ∧
    ∃ A≥0, ∃ R : ℝ, ∀ z,b≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4

theorem contour_admissible_line_integrable {b : ℝ} {V : ℂ → F}
    (h : CausalContourAdmissible b V) (t : ℝ) :
    Integrable (fun y => contourInput V t (TimeJet.line b y)) := by
  obtain ⟨ha,A,hA,R,hR⟩ := h
  have he := TimeJet.jetInput_integrable hA hR
      (continuous_iff_continuousAt.mpr fun x =>
        (ha _ (by simp)).continuousAt.comp (TimeJet.continuous_line b).continuousAt)
      (k:=0) (by omega) t
  convert he using 1
  funext y
  simp [TimeJet.jetInput,contourInput]

theorem contour_admissible_time {b : ℝ} {V : ℂ → F} (h : CausalContourAdmissible b V) :
    Continuous (inverseContour V b) ∧ (∀ t≤0,inverseContour V b t=0) := by
  obtain ⟨ha,A,hA,R,hR⟩ := h
  obtain ⟨hC,hn,-⟩ := actual_contour_inverse_basic hA hR ha
  have h₀ : inverseContour V b 0=0 := by
    have hcl : IsClosed {t : ℝ | inverseContour V b t=0} := isClosed_eq hC continuous_const
    have hs : Iio (0:ℝ) ⊆ {t : ℝ | inverseContour V b t=0} := fun t ht => hn t ht
    exact (closure_minimal hs hcl) (by simp [closure_Iio])
  exact ⟨hC,fun t ht => ht.lt_or_eq.elim (hn t) (fun he => he.symm ▸ h₀)⟩

theorem contour_admissible_apply_clm {b : ℝ} {V : ℂ → F}
    (h : CausalContourAdmissible b V) (L : F →L[ℂ] G) (t : ℝ) :
    inverseContour (fun z=>L (V z)) b t=L (inverseContour V b t) := by
  have hI := contour_admissible_line_integrable h t
  rw [← TimeJet.contourJet_zero,← TimeJet.contourJet_zero]
  simp only [TimeJet.contourJet,TimeJet.jetInput,pow_zero,one_smul]
  change Integrable (fun y => Complex.exp (TimeJet.line b y*(t:ℂ)) • V (TimeJet.line b y)) at hI
  rw [← Complex.coe_smul,← Complex.coe_smul, map_smul,← L.integral_comp_comm hI]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  exact (L.map_smul _ _).symm

theorem contour_admissible_add {b : ℝ} {V W : ℂ → F}
    (hV : CausalContourAdmissible b V) (hW : CausalContourAdmissible b W) (t : ℝ) :
    inverseContour (fun z=>V z+W z) b t=inverseContour V b t+inverseContour W b t := by
  have hI := contour_admissible_line_integrable hV t
  have hJ := contour_admissible_line_integrable hW t
  rw [← TimeJet.contourJet_zero,← TimeJet.contourJet_zero,← TimeJet.contourJet_zero]
  simp only [TimeJet.contourJet,TimeJet.jetInput,pow_zero,one_smul,smul_add]
  change (2*Real.pi:ℝ)⁻¹ • (∫ y, contourInput V t (TimeJet.line b y)+contourInput W t (TimeJet.line b y)) = _
  rw [integral_add hI hJ,smul_add]
  rfl

theorem contour_admissible_graph {b : ℝ} {V W : ℂ → H}
    (hV : CausalContourAdmissible b V) (hW : CausalContourAdmissible b W) (t : ℝ)
    (U : ℝ → H →L[ℂ] H) (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v)
    (hgraph : ∀ z,b≤z.re → InGeneratorGraph U (V z) (W z)) :
    InGeneratorGraph U (inverseContour V b t) (inverseContour W b t) := by
  rw [← TimeJet.contourJet_zero,← TimeJet.contourJet_zero]
  simp only [TimeJet.contourJet,TimeJet.jetInput,pow_zero,one_smul]
  rw [← Complex.coe_smul,← Complex.coe_smul]
  apply generatorGraph_scalar U hU hc hu h0
  apply generatorGraph_integral U hU hc hu h0 _ _
    (contour_admissible_line_integrable hV t) (contour_admissible_line_integrable hW t)
  filter_upwards [] with y
  exact generatorGraph_scalar U hU hc hu h0 _ (hgraph _ (by simp))

theorem contour_admissible_primitive {b : ℝ} {V : ℂ → F} (hb : 0<b)
    (hV : CausalContourAdmissible b V)
    (hX : CausalContourAdmissible b (fun z => z⁻¹ • V z)) (t : ℝ) :
    inverseContour (fun z => z⁻¹ • V z) b t = primitive (inverseContour V b) t := by
  let X := fun z : ℂ => z⁻¹ • V z
  have hX₀ := (contour_admissible_time hX).2 0 le_rfl
  obtain ⟨hXa,A,hA,R,hR⟩ := hX
  have hC : Continuous (fun y => X (TimeJet.line b y)) :=
    continuous_iff_continuousAt.mpr fun x =>
        (hXa _ (by simp)).continuousAt.comp (TimeJet.continuous_line b).continuousAt
  have hJ : TimeJet.contourJet X b 1=inverseContour V b := by
    funext t
    rw [←TimeJet.contourJet_zero]
    unfold TimeJet.contourJet
    congr 1
    apply integral_congr_ae
    filter_upwards [] with y
    have hz : TimeJet.line b y≠0 := by
      intro he
      have hzer := congrArg Complex.re he
      simp only [TimeJet.line_re,Complex.zero_re] at hzer
      linarith
    simp only [TimeJet.jetInput,pow_zero,pow_one,one_smul,X,smul_smul,mul_inv_cancel₀ hz]
  have hd (τ : ℝ) : HasDerivAt (inverseContour X b) (inverseContour V b τ) τ := by
    rw [← TimeJet.contourJet_zero, ← hJ]
    exact TimeJet.contourJet_derivative hA hR hC (k:=0) (by omega) τ
  have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=inverseContour X b) (f':=inverseContour V b) (a:=0) (b:=t)
    (fun x _ => hd x) ((contour_admissible_time hV).1.intervalIntegrable 0 t)
  change inverseContour X b 0=0 at hX₀
  rw [hX₀,sub_zero] at hp
  exact hp.symm

#print axioms contour_admissible_graph
#print axioms contour_admissible_primitive
end MZResidue
