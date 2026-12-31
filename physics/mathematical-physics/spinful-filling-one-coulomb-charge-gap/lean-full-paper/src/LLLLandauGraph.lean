import LLLLandauLp
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set

abbrev LandauAmbient (L : ℝ) := LandauL2 L × (LandauL2 L × LandauL2 L)

def landauMagY (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :=
  magneticY p.1 (f p) (landauDy f p)

theorem landau_magY_cont {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    Continuous (landauMagY f) := by
  unfold landauMagY magneticY
  exact (landau_partial_y_contDiff hf).continuous.add
    ((continuous_const.mul (Complex.ofRealCLM.continuous.comp continuous_fst)).mul hf.continuous)

def landauGraph (L : ℝ) (f : ℝ × ℝ → ℂ) : LandauAmbient L :=
  (landauToLp L f, landauToLp L (landauDx f), landauToLp L (landauMagY f))

def landauCore (L : ℝ) : Set (LandauAmbient L) :=
  {z | ∃ f : ℝ × ℝ → ℂ, ContDiff ℝ 2 f ∧ landauTwisted L f ∧ landauGraph L f=z}

/-- The magnetic graph norm completion of smooth twisted physical sections. -/
def landauH1 (L : ℝ) : Set (LandauAmbient L) := closure (landauCore L)

def landauGraphEnergy {L : ℝ} (z : LandauAmbient L) :=
  ‖z.2.1‖^2 + ‖z.2.2‖^2
def landauGraphMass {L : ℝ} (z : LandauAmbient L) := ‖z.1‖^2
def landauGraphFirst {L : ℝ} (z : LandauAmbient L) := z.2.1 - I • z.2.2

theorem landau_graph_smooth_mass {f : ℝ × ℝ → ℂ} {L : ℝ} (hf : ContDiff ℝ 2 f) :
    landauGraphMass (landauGraph L f)=landauSmoothMass L f :=
  landau_ToLp_square (landau_square_memLp hf.continuous L)

theorem landau_graph_smooth_energy {f : ℝ × ℝ → ℂ} {L : ℝ} (hf : ContDiff ℝ 2 f) :
    landauGraphEnergy (landauGraph L f)=landauSmoothEnergy L f := by
  have hx := (landau_partial_x_contDiff hf).continuous
  have hy := landau_magY_cont hf
  unfold landauGraphEnergy landauGraph landauSmoothEnergy
  rw [landau_ToLp_square (landau_square_memLp hx L), landau_ToLp_square (landau_square_memLp hy L)]
  exact (integral_add (landau_square_integrable (hx.norm.pow 2) L)
    (landau_square_integrable (hy.norm.pow 2) L)).symm

theorem landau_graph_first_ae {f : ℝ × ℝ → ℂ} {L : ℝ} (hf : ContDiff ℝ 2 f) :
    landauGraphFirst (landauGraph L f) =ᵐ[landauSquareMeasure L]
      fun p => landauFirst p.1 (f p) (landauDx f p) (landauDy f p) := by
  have hx := landau_ToLp_ae (landau_square_memLp (landau_partial_x_contDiff hf).continuous L)
  have hy := landau_ToLp_ae (landau_square_memLp (landau_magY_cont hf) L)
  change (landauToLp L (landauDx f) - I • landauToLp L (landauMagY f) : LandauL2 L) =ᵐ[_] _
  filter_upwards [Lp.coeFn_sub (landauToLp L (landauDx f)) (I • landauToLp L (landauMagY f)),
    Lp.coeFn_smul I (landauToLp L (landauMagY f)),hx,hy] with p hz hw hxp hyp
  simp only [Pi.sub_apply] at hz
  simp only [Pi.smul_apply,smul_eq_mul] at hw
  simp only [landauFirst,landauMagY] at hyp ⊢
  rw [hz,hw,hxp,hyp]

theorem landau_graph_smooth_first {f : ℝ × ℝ → ℂ} {L : ℝ} (hf : ContDiff ℝ 2 f) :
    ‖landauGraphFirst (landauGraph L f)‖^2=landauSmoothFirstEnergy L f := by
  rw [landau_Lp_square]
  exact integral_congr_ae ((landau_graph_first_ae (L:=L) hf).mono fun p h=>by simp only [h])

theorem landau_graph_form_all {L : ℝ} (hL : 0≤L) {z : LandauAmbient L} (hz : z∈landauH1 L) :
    ‖landauGraphFirst z‖^2 = landauGraphEnergy z-landauGraphMass z := by
  let S : Set (LandauAmbient L) := {z | ‖landauGraphFirst z‖^2 = landauGraphEnergy z-landauGraphMass z}
  have hc : IsClosed S := isClosed_eq
    (show Continuous (fun z : LandauAmbient L => ‖landauGraphFirst z‖^2) from
      ((continuous_fst.comp continuous_snd).sub
        ((continuous_const : Continuous (fun _ : LandauAmbient L => I)).smul
          (continuous_snd.comp continuous_snd))).norm.pow 2)
    (show Continuous (fun z : LandauAmbient L => landauGraphEnergy z-landauGraphMass z) from
      (((continuous_fst.comp continuous_snd).norm.pow 2).add
        ((continuous_snd.comp continuous_snd).norm.pow 2)).sub (continuous_fst.norm.pow 2))
  apply (closure_minimal (s:=landauCore L) (t:=S) ?_ hc) hz
  rintro _ ⟨f,hf,ht,rfl⟩
  change ‖landauGraphFirst (landauGraph L f)‖^2=_ 
  rw [landau_graph_smooth_first hf,landau_graph_smooth_energy hf,landau_graph_smooth_mass hf]
  exact landau_smooth_square_identity hL hf ht

#print axioms landau_graph_smooth_mass
#print axioms landau_graph_smooth_energy
#print axioms landau_graph_first_ae
#print axioms landau_graph_form_all
end
end LLLCharge
