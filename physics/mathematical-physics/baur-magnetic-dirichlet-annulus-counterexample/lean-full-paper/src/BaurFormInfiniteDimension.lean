import BaurPhysicalInfiniteForm
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

def baurSmoothFormValue (B:ℝ) {Ω:Set ℂ} {f:ℂ→ℂ} (hf:BaurSmoothDirichlet Ω f):baurFormSpace B Ω :=
  ⟨baurHilbertEquiv.symm (baurMagGraph B f),by
    change baurHilbertEquiv (baurHilbertEquiv.symm (baurMagGraph B f))∈baurMagH10Submodule B Ω
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact subset_closure ⟨f,hf,rfl⟩⟩

theorem baur_smooth_form_value_class (B:ℝ) {Ω:Set ℂ} {f:ℂ→ℂ} (hf:BaurSmoothDirichlet Ω f):
    baurFormClass (baurSmoothFormValue B hf)=baurMagGraph B f :=
  baurHilbertEquiv.apply_symm_apply _

theorem baur_smooth_form_value_inclusion (B:ℝ) {Ω:Set ℂ} (hΩ:IsOpen Ω) {f:ℂ→ℂ} (hf:BaurSmoothDirichlet Ω f):
    ((baurFormInclusion B hΩ.measurableSet (baurSmoothFormValue B hf)):BaurPlaneL2)=baurPlaneToLp f := by
  change (baurFormClass (baurSmoothFormValue B hf)).1=_
  rw [baur_smooth_form_value_class]
  rfl

theorem baur_form_infinite_dimensional (B:ℝ) {Ω:Set ℂ} (hΩ:IsOpen Ω) (hne:Ω.Nonempty):
    ¬FiniteDimensional ℂ (baurFormSpace B Ω) := by
  intro hfin
  letI:FiniteDimensional ℂ (baurFormSpace B Ω):=hfin
  let n:=Module.finrank ℂ (baurFormSpace B Ω)+1
  obtain ⟨z,hz⟩:=hne
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hΩ z hz
  let V(i:Fin n):baurFormSpace B Ω:=baurSmoothFormValue B (baur_bump_function_dirichlet hr hball i)
  have hI:LinearIndependent ℂ V:=by
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    let T:baurFormSpace B Ω→L[ℂ] BaurPlaneL2:=(baurPhysicalState Ω).subtypeL.comp (baurFormInclusion B hΩ.measurableSet)
    have H:=congrArg T h
    rw [map_sum,map_zero] at H
    have hTV(j:Fin n):T (V j)=baurPlaneToLp (baurBumpFunction z r hr j):=
      baur_smooth_form_value_inclusion B hΩ (baur_bump_function_dirichlet hr hball j)
    simp_rw [map_smul,hTV] at H
    exact (Fintype.linearIndependent_iff.mp (baur_bump_Lp_independent hr hball n) c H) i
  have H:=hI.fintype_card_le_finrank
  simp only [Fintype.card_fin,n] at H
  omega

#print axioms baur_smooth_form_value_inclusion
#print axioms baur_form_infinite_dimensional
end BaurAnnulus
