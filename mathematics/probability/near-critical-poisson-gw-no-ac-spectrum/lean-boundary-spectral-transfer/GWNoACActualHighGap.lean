import GWNoACHyperbolicGap
import GWNoACHyperbolicMatrix

open scoped ENNReal
open MeasureTheory Function GWHighEnergy
noncomputable section
namespace GWNoAC

def gCube (E : ℝ) : Upper ≃ᵐ Upper := (moebiusU E).trans ((moebiusU E).trans (moebiusU E))
def gCubeM (E : ℝ) : GWHighEnergy.M := GWHighEnergy.mul (GWHighEnergy.mul (g E) (g E)) (g E)
def reverseCube (E : ℝ) : Upper ≃ᵐ Upper := (moebiusU E).symm.trans ((moebiusU E).symm.trans (moebiusU E).symm)

theorem gCube_rep (E : ℝ) : Represents (gCube E) (gCubeM E) :=
  represents_trans (moebius_rep E) (represents_trans (moebius_rep E) (moebius_rep E))

theorem reverseCube_rep (E : ℝ) : Represents (reverseCube E) (adj (gCubeM E)) := by
  have h := represents_trans (moebius_symm_rep E)
    (represents_trans (moebius_symm_rep E) (moebius_symm_rep E))
  have he : GWHighEnergy.mul (GWHighEnergy.mul (adj (g E)) (adj (g E))) (adj (g E)) =
      adj (gCubeM E) := by
    ext <;> simp [gCubeM,GWHighEnergy.mul,adj,g] <;> ring
  rw [he] at h
  exact h

def relativeCube (E : ℝ) : Upper ≃ᵐ Upper :=
  (gCube E).trans ((shiftU (-1/E)).trans (reverseCube E))

theorem relative_rep (E : ℝ) (hE : (gCubeM E).c≠0) :
    let A := gCubeM E
    let t := -1/E
    Represents (relativeCube E) ⟨1+t*A.d*A.c,t*A.d^2,-t*A.c^2,1-t*A.d*A.c⟩ := by
  let A := gCubeM E
  let t : ℝ := -1/E
  have hDet : det A=1 := by
    simp only [A,gCubeM,det_mul_mob]
    simp [g,det]
  have h := represents_trans (gCube_rep E) (represents_trans (shift_rep t) (reverseCube_rep E))
  have he := conjugate_explicit A.a A.b A.c A.d t hDet
  have hA : (⟨A.a,A.b,A.c,A.d⟩ : GWHighEnergy.M)=A := by cases A; rfl
  rw [hA] at he
  rw [he] at h
  exact h

def calibrate (c d : ℝ) (hc : c≠0) : Upper ≃ᵐ Upper :=
  (shiftU (d/c)).trans (dilateU |c| (abs_pos.mpr hc))

def calibrateInv (c d : ℝ) (hc : c≠0) : Upper ≃ᵐ Upper :=
  (dilateU (1/|c|) (by positivity)).trans (shiftU (-d/c))

theorem calibrate_inverse (c d : ℝ) (hc : c≠0) : (calibrate c d hc).symm=calibrateInv c d hc := by
  ext z
  change (((|c|⁻¹ : ℝ):ℂ)*z.val)+((-(d/c):ℝ):ℂ) =
    (((1/|c|:ℝ):ℂ)*z.val)+((-d/c:ℝ):ℂ)
  simp [neg_div]

theorem calibrated_rep {T : Upper ≃ᵐ Upper} {A : GWHighEnergy.M} (hT : Represents T A)
    (c d : ℝ) (hc : c≠0) :
    Represents ((calibrateInv c d hc).trans (T.trans (calibrate c d hc)))
      (GWHighEnergy.mul (GWHighEnergy.mul (diag |c|) (GWHighEnergy.mul (GWHighEnergy.mul (upper (d/c)) A)
        (upper (-d/c)))) (diag (1/|c|))) := by
  have hk : 0 < |c| := abs_pos.mpr hc
  have hK : 0 < 1/|c| := by positivity
  have hh := represents_trans (represents_trans (dilate_rep (1/|c|) hK) (shift_rep (-d/c)))
    (represents_trans hT (represents_trans (shift_rep (d/c)) (dilate_rep |c| hk)))
  have he : GWHighEnergy.mul (GWHighEnergy.mul (GWHighEnergy.mul (diag |c|) (upper (d/c))) A)
     (GWHighEnergy.mul (upper (-d/c)) (diag (1/|c|))) =
      GWHighEnergy.mul (GWHighEnergy.mul (diag |c|) (GWHighEnergy.mul (GWHighEnergy.mul (upper (d/c)) A)
        (upper (-d/c)))) (diag (1/|c|)) := by
    ext <;> simp [GWHighEnergy.mul,upper,diag] <;> try ring <;> simp
  exact he ▸ hh

theorem normalized_actual_maps (E : ℝ) (hE : 4≤|E|) :
    let A := gCubeM E
    let t : ℝ := -1/E
    ∃ hc : A.c≠0,
      15/4 ≤ |(|A.c| * t)| ∧ 15/4 ≤ |(t*A.c^2/|A.c|)| ∧
      ((calibrate A.c A.d hc).symm.trans ((shiftU t).trans (calibrate A.c A.d hc)) = shiftU (|A.c| * t)) ∧
      ((calibrate A.c A.d hc).symm.trans ((relativeCube E).trans (calibrate A.c A.d hc)) =
        lowerU (t*A.c^2/|A.c|)) := by
  let A := gCubeM E
  let t : ℝ := -1/E
  have hC : A.c=E^2-1 := cube_lower_left E
  have hc : A.c≠0 := by nlinarith [sq_abs E,sq_nonneg (|E|-4)]
  have hMagnitude : 15/4 ≤ |t*A.c| := by simpa [hC,t] using cutoff E hE
  have hEq := equal_magnitudes t A.c hc
  have h₂ : |(t*A.c^2/|A.c|)| =|t*A.c| := by
    simpa only [neg_mul,neg_div,abs_neg] using hEq.2
  have normed := normalized t A.c A.d hc
  dsimp only at normed
  have hK := calibrate_inverse A.c A.d hc
  refine ⟨hc,hEq.1.symm ▸ hMagnitude,h₂.symm ▸ hMagnitude,?_,?_⟩
  · rw [hK]
    have hr := calibrated_rep (shift_rep t) A.c A.d hc
    rw [normed.1] at hr
    exact represents_eq hr (shift_rep _)
  · rw [hK]
    have hr := calibrated_rep (relative_rep E hc) A.c A.d hc
    rw [normed.2] at hr
    have hl := lower_rep (t * A.c^2 / |A.c|)
    have hqE : -(t * A.c^2 / |A.c|) = -t * A.c^2 / |A.c| := by ring
    rw [hqE] at hl
    exact represents_eq hr hl

#print axioms normalized_actual_maps
end GWNoAC
