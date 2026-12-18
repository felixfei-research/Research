import MZFilteredAmbientActionDraft

open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

theorem inverseContour_congr_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (b t : ℝ) {U V : ℂ → F} (h : ∀ z,z.re=b → U z=V z) :
    inverseContour U b t=inverseContour V b t := by
  rw [← TimeJet.contourJet_zero, ← TimeJet.contourJet_zero]
  unfold TimeJet.contourJet
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  unfold TimeJet.jetInput
  rw [h _ (TimeJet.line_re b y)]

@[simp] theorem inverseContour_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (b t : ℝ) : inverseContour (fun _ => (0:F)) b t=0 := by
  rw [← TimeJet.contourJet_zero]
  simp [TimeJet.contourJet,TimeJet.jetInput]

theorem contour_admissible_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {b : ℝ} {V W : ℂ → F} (hV : CausalContourAdmissible b V)
    (hW : CausalContourAdmissible b W) (t : ℝ) :
    inverseContour (fun z=>V z-W z) b t=inverseContour V b t-inverseContour W b t := by
  have hI := contour_admissible_line_integrable hV t
  have hJ := contour_admissible_line_integrable hW t
  rw [← TimeJet.contourJet_zero,← TimeJet.contourJet_zero,← TimeJet.contourJet_zero]
  simp only [TimeJet.contourJet,TimeJet.jetInput,pow_zero,one_smul,smul_sub]
  change (2*Real.pi:ℝ)⁻¹ • (∫ y, contourInput V t (TimeJet.line b y)-contourInput W t (TimeJet.line b y)) = _
  rw [integral_sub hI hJ,smul_sub]
  rfl

theorem contour_admissible_differentiable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {b : ℝ} {V : ℂ → F} (hV : CausalContourAdmissible b V) :
    Differentiable ℝ (inverseContour V b) := by
  obtain ⟨ha,A,hA,R,hR⟩ := hV
  intro t
  rw [← TimeJet.contourJet_zero]
  exact (TimeJet.contourJet_derivative hA hR
    (continuous_iff_continuousAt.mpr fun y =>
      (ha _ (by simp)).continuousAt.comp (TimeJet.continuous_line b).continuousAt)
    (k:=0) (by omega) t).differentiableAt

theorem filtered_symbol_decay
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ) (hρ : 0<ρ) {b : ℝ} (hb : 0<b) {k : ℕ}
    {F : ℂ → E} (hF : SymbolDecay b k F) :
    SymbolDecay b k (fun z => (filteredMatrix (actualG U J z) z ρ).toEuclideanLin (F z)) := by
  obtain ⟨ha,C,hC,h⟩ := hF
  refine ⟨fun z hz => matrix_action_analytic
      (filtered_actual_analytic U J hU hc hu h0 ρ hρ (hb.trans_le hz)) (ha z hz),
    C/ρ,by positivity,?_⟩
  intro z hz h1
  calc
    _ ≤ (1/ρ)*‖F z‖ := filtered_action_bound U J hU hc hu h0 z (hb.trans_le hz) ρ hρ _
    _ ≤ (1/ρ)*(C/‖z‖^k) := mul_le_mul_of_nonneg_left (h z hz h1) (by positivity)
    _ = _ := by ring

theorem filtered_symbol_driving_equation
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ) (hρ : 0<ρ) (z : ℂ) (hz : 0<z.re) (f : E) :
    let r := (filteredMatrix (actualG U J z) z ρ).toEuclideanLin f
    (actualG U J z).toEuclideanLin (f+(z-(ρ:ℂ)) • r)=r := by
  let G := actualG U J z
  let A := shiftedInvMatrix G z ρ
  let r := (A⁻¹).toEuclideanLin f
  have hG := actualG_right_invertible U J hU hc hu h0 z hz
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr <|
    shiftedInvMatrix_det_ne G z ρ hρ hG (actualG_strong_real U J hU hc hu h0 z hz)
  have he : A.toEuclideanLin r=f := by
    rw [← matrix_action_comp,Matrix.mul_nonsing_inv _ ha,matrix_action_one]
  have hf : f+(z-(ρ:ℂ)) • r=(G⁻¹).toEuclideanLin r := by
    rw [←he]
    unfold A shiftedInvMatrix
    rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,matrix_action_one,
      add_assoc,← add_smul]
    simp
  change G.toEuclideanLin (f+(z-(ρ:ℂ)) • r)=r
  rw [hf,←matrix_action_comp,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG),matrix_action_one]

set_option maxHeartbeats 1600000 in
theorem actual_rapid_graph_history
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ b : ℝ) (hρ : 0<ρ) (hb : 0<b)
    (F : ℂ → E) (hF : SymbolDecay b 5 F) :
    let f := inverseContour F b
    let r := inverseContour (fun z => (filteredMatrix (actualG U J z) z ρ).toEuclideanLin (F z)) b
    ∃ q : ℝ → H, Differentiable ℝ q ∧ Continuous q ∧ Continuous r ∧ (∀ t≤0,q t=0 ∧ r t=0) ∧
      (∀ t,J.toContinuousLinearMap.adjoint (q t)=0) ∧
      (∀ t, InGeneratorGraph U (primitive (fun s => q s+J (r s)) t)
        (q t+J ((ρ:ℂ) • primitive r t-primitive f t))) := by
  let j : E →L[ℂ] H := J.toContinuousLinearMap
  let p : H →L[ℂ] E := j.adjoint
  let R := fun z => (filteredMatrix (actualG U J z) z ρ).toEuclideanLin (F z)
  let D := fun z => F z+(z-(ρ:ℂ)) • R z
  let V := fun z => semigroupLaplace U z (j (D z))
  let Q := fun z => V z-j (R z)
  let X := fun z : ℂ => z⁻¹ • V z
  let P := fun z : ℂ => z⁻¹ • R z
  let S := fun z : ℂ => z⁻¹ • F z
  let B := fun z => (ρ:ℂ) • P z-S z
  let Y := fun z => Q z+j (B z)
  let f := inverseContour F b
  let r := inverseContour R b
  let q := inverseContour Q b
  have hR5 : SymbolDecay b 5 R := filtered_symbol_decay U J hU hc hu h0 ρ hρ hb hF
  have hR := (hR5.lower (show 4≤5 by decide)).contour
  have hFc := (hF.lower (show 4≤5 by decide)).contour
  have hD : SymbolDecay b 4 D := (hF.lower (show 4≤5 by decide)).add (hR5.smul_shift (ρ:ℂ))
  have hV : SymbolDecay b 4 V := ambient_laplace_symbol_decay U J hU hc hb hD
  have hQ : SymbolDecay b 4 Q := hV.sub ((hR5.lower (show 4≤5 by decide)).clm j)
  have hX : SymbolDecay b 4 X := (hV.inv_smul hb).lower (by decide)
  have hP : SymbolDecay b 4 P := (hR5.inv_smul hb).lower (by decide)
  have hS : SymbolDecay b 4 S := (hF.inv_smul hb).lower (by decide)
  let C : E →L[ℂ] E := (ρ:ℂ) • ContinuousLinearMap.id ℂ E
  have hC (v : E) : C v=(ρ:ℂ) • v := rfl
  have hCP : SymbolDecay b 4 (fun z => (ρ:ℂ) • P z) := hP.clm C
  have hB : SymbolDecay b 4 B := hCP.sub hS
  have hY : SymbolDecay b 4 Y := hQ.add (hB.clm j)
  have hpr (v : E) : p (j v)=v := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact J.inner_map_map _ _
  have hpV (z : ℂ) (hz : b≤z.re) : p (V z)=R z := by
    have h : p (V z)=(actualG U J z).toEuclideanLin (D z) := by
      apply ext_inner_left ℂ
      intro w
      rw [ContinuousLinearMap.adjoint_inner_right,actualG_action_pair U J hU hc z (hb.trans_le hz)]
      rfl
    exact h.trans (filtered_symbol_driving_equation U J hU hc hu h0 ρ hρ z (hb.trans_le hz) (F z))
  have hpQ (t : ℝ) : p (q t)=0 := by
    rw [← contour_admissible_apply_clm hQ.contour p t]
    rw [inverseContour_congr_line b t (V:=fun _ => (0:E))]
    · exact inverseContour_zero b t
    · intro z hz
      change p (V z-j (R z))=0
      rw [map_sub,hpV z hz.ge,hpr,sub_self]
  have hQV (t : ℝ) : inverseContour V b t=q t+j (r t) := by
    rw [← contour_admissible_apply_clm hR j t, ← contour_admissible_add hQ.contour ((hR5.lower (show 4≤5 by decide)).clm j).contour t]
    apply inverseContour_congr_line
    intro z hz
    change V z=V z-j (R z)+j (R z)
    abel
  have hXT (t : ℝ) : inverseContour X b t=primitive (fun s => q s+j (r s)) t := by
    rw [contour_admissible_primitive hb hV.contour hX.contour]
    exact congrArg (fun w => primitive w t) (funext hQV)
  have hYT (t : ℝ) : inverseContour Y b t=q t+j ((ρ:ℂ) • primitive r t-primitive f t) := by
    rw [contour_admissible_add hQ.contour (hB.clm j).contour,
      contour_admissible_apply_clm hB.contour j,contour_admissible_sub hCP.contour hS.contour]
    rw [show inverseContour (fun z => (ρ:ℂ) • P z) b t = C (inverseContour P b t) from
      contour_admissible_apply_clm hP.contour C t, hC,
      contour_admissible_primitive hb hR hP.contour,contour_admissible_primitive hb hFc hS.contour]
  have hXY (z : ℂ) (hz : b≤z.re) : InGeneratorGraph U (X z) (Y z) := by
    have hl := actual_laplace_generator_pair U hU hc hu h0 z (hb.trans_le hz) (j (D z))
    have h := generatorGraph_scalar U hU hc hu h0 z⁻¹ hl
    have hz0 : z≠0 := fun e => by rw [e,Complex.zero_re] at hz; linarith
    change InGeneratorGraph U (X z) (z⁻¹ • (z • V z-j (D z))) at h
    have eY : z⁻¹ • (z • V z-j (D z))=Y z := by
      rw [smul_sub,smul_smul,inv_mul_cancel₀ hz0,one_smul,←map_smul]
      unfold Y Q B P S D
      rw [smul_add,smul_smul, mul_sub,inv_mul_cancel₀ hz0,sub_smul,one_smul,map_add,map_sub]
      rw [mul_comm z⁻¹ (ρ:ℂ),←smul_smul,map_sub]
      abel
    rwa [eY] at h
  refine ⟨q,contour_admissible_differentiable hQ.contour,(contour_admissible_time hQ.contour).1,(contour_admissible_time hR).1,
    fun t ht=>⟨(contour_admissible_time hQ.contour).2 t ht,(contour_admissible_time hR).2 t ht⟩,hpQ,?_⟩
  intro t
  exact hXT t ▸ hYT t ▸ contour_admissible_graph hX.contour hY.contour t U hU hc hu h0 hXY

#print axioms actual_rapid_graph_history
end MZResidue
