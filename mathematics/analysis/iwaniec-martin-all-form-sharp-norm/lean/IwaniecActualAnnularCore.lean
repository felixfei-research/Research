import IwaniecActualAnnularHodgeAction
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped SchwartzMap FourierTransform BigOperators ENNReal
namespace IwaniecMartin
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "S" => 𝓢(V,W)

def ActualAnnularSpectrum (g:S) : Prop :=
  HasCompactSupport g ∧ ∃ r:ℝ,0<r ∧ ∀ ξ,‖ξ‖≤r→g ξ=0

def actualAnnularSpectralCore : Submodule ℂ S where
  carrier := {g | ActualAnnularSpectrum g}
  zero_mem' := ⟨by change HasCompactSupport (0:V→W); simp [HasCompactSupport,tsupport],1,by norm_num,by simp⟩
  add_mem' := by
    rintro f g ⟨hf,r,hr,hfr⟩ ⟨hg,s,hs,hgs⟩
    refine ⟨hf.add hg,min r s,lt_min hr hs,?_⟩
    intro ξ hξ
    rw [SchwartzMap.add_apply,hfr ξ (hξ.trans (min_le_left _ _)),hgs ξ (hξ.trans (min_le_right _ _)),zero_add]
  smul_mem' := by
    rintro c f ⟨hf,r,hr,hfr⟩
    refine ⟨hf.smul_left,r,hr,?_⟩
    intro ξ hξ
    rw [SchwartzMap.smul_apply,hfr ξ hξ,smul_zero]

theorem actual_annular_cutoff_in_core (j:ℕ) (g:S) : actualAnnularSchwartz j g∈actualAnnularSpectralCore := by
  exact ⟨actual_annular_schwartz_compact j g,1/((j:ℝ)+2),by positivity,actual_annular_schwartz_zero_inner j g⟩

def actualAnnularCoreOutput (g:actualAnnularSpectralCore (n:=n)) : S :=
  actualAnnularHodgeOutput g.1 (Classical.choose g.2.2) (Classical.choose_spec g.2.2).1
    g.2.1 (Classical.choose_spec g.2.2).2

theorem actual_annular_core_L2 (g:actualAnnularSpectralCore (n:=n)) :
    actualHodgeL2 (((SchwartzMap.fourierTransformCLE ℂ).symm g.1).toLp 2 volume)=
       (actualAnnularCoreOutput g).toLp 2 volume :=
  actual_annular_hodge_L2_action _ _ _ _ _

def actualAnnularCoreLinear : actualAnnularSpectralCore (n:=n)→ₗ[ℂ] S where
  toFun := actualAnnularCoreOutput
  map_add' f g := by
    apply SchwartzMap.injective_toLp 2 volume
    change (actualAnnularCoreOutput (f+g)).toLp 2 volume=
      (SchwartzMap.toLpCLM ℂ W 2 volume) (actualAnnularCoreOutput f+actualAnnularCoreOutput g)
    rw [←actual_annular_core_L2,map_add]
    change actualHodgeL2 ((SchwartzMap.toLpCLM ℂ W 2 volume) ((SchwartzMap.fourierTransformCLE ℂ).symm (f.1+g.1)))=
      (actualAnnularCoreOutput f).toLp 2 volume+(actualAnnularCoreOutput g).toLp 2 volume
    rw [map_add,map_add,map_add]
    change actualHodgeL2 (((SchwartzMap.fourierTransformCLE ℂ).symm f.1).toLp 2 volume)+
      actualHodgeL2 (((SchwartzMap.fourierTransformCLE ℂ).symm g.1).toLp 2 volume)=_
    rw [actual_annular_core_L2,actual_annular_core_L2]
  map_smul' c f := by
    apply SchwartzMap.injective_toLp 2 volume
    change (actualAnnularCoreOutput (c•f)).toLp 2 volume=
      (SchwartzMap.toLpCLM ℂ W 2 volume) (c•actualAnnularCoreOutput f)
    rw [←actual_annular_core_L2,map_smul]
    change actualHodgeL2 ((SchwartzMap.toLpCLM ℂ W 2 volume) ((SchwartzMap.fourierTransformCLE ℂ).symm (c•f.1)))=
      c•(actualAnnularCoreOutput f).toLp 2 volume
    rw [map_smul,map_smul,map_smul]
    change c•actualHodgeL2 (((SchwartzMap.fourierTransformCLE ℂ).symm f.1).toLp 2 volume)=_
    rw [actual_annular_core_L2]

theorem actual_annular_core_norm_upper (g:actualAnnularSpectralCore (n:=n)) (p:ℝ) (hp:2<p) :
    ‖(actualAnnularCoreOutput g).toLp (ENNReal.ofReal p) volume‖≤
      (p-1)*‖((SchwartzMap.fourierTransformCLE ℂ).symm g.1).toLp (ENNReal.ofReal p) volume‖ := by
  change ‖((actualAnnularCoreOutput g).memLp _ _).toLp _‖≤
      (p-1)*‖(((SchwartzMap.fourierTransformCLE ℂ).symm g.1).memLp _ _).toLp _‖
  rw [actual_Lp_norm_eq_power_root volume p (by linarith),actual_Lp_norm_eq_power_root volume p (by linarith)]
  exact actual_annular_hodge_integral_upper _ _ _ _ _ p hp

#print axioms IwaniecMartin.actualAnnularSpectralCore
#print axioms IwaniecMartin.actual_annular_cutoff_in_core
#print axioms IwaniecMartin.actualAnnularCoreOutput
#print axioms IwaniecMartin.actual_annular_core_L2
#print axioms IwaniecMartin.actualAnnularCoreLinear
#print axioms IwaniecMartin.actual_annular_core_norm_upper
end IwaniecMartin
