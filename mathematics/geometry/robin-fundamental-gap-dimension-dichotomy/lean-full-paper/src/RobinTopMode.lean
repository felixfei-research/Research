import RobinGroundVariational
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
set_option maxHeartbeats 1200000

theorem top_mode_of_mass {J : H→L[ℝ]F} {μ : ℝ} (hμ : 0<μ)
    (hMax : ∀ x,‖J x‖^2≤μ*‖x‖^2) (x : H) (hx : ‖J x‖^2=μ*‖x‖^2) :
    endoGram J x=μ•x := by
  by_cases h0 : x=0
  · simp [h0]
  let y := ‖x‖⁻¹ • x
  have hn : 0<‖x‖:=norm_pos_iff.mpr h0
  have hy : ‖y‖=1 := by
    simp [y,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),hn.ne']
  have hJ : ‖J y‖^2=μ := by
    dsimp [y]
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),mul_pow,hx,inv_pow]
    field_simp
  have hNormJ : ‖J‖≤Real.sqrt μ := by
    apply J.opNorm_le_bound (Real.sqrt_nonneg _)
    intro z
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hμ.le]
    exact hMax z
  have hJysq : ‖J y‖=Real.sqrt μ := by rw [←hJ,Real.sqrt_sq (norm_nonneg _)]
  have hJn : ‖J y‖=‖J‖:= le_antisymm (by simpa [hy] using J.le_opNorm y) (hNormJ.trans_eq hJysq.symm)
  have H := endo_gram_max_vector J hy hJn
  rw [←hJn,hJ] at H
  change endoGram J (‖x‖⁻¹ • x)=μ • (‖x‖⁻¹ • x) at H
  rw [map_smul,smul_comm μ] at H
  have HH := congrArg (fun z=>‖x‖ • z) H
  simpa [smul_smul,hn.ne'] using HH

theorem top_mode_plus {J : H→L[ℝ]F} {μ : ℝ} {x y : H}
    (hx : endoGram J x=μ•x) (hy : endoGram J y=μ•y) :
    endoGram J (x+y)=μ•(x+y) := by rw [map_add,hx,hy,smul_add]

theorem top_mode_minus {J : H→L[ℝ]F} {μ : ℝ} {x y : H}
    (hx : endoGram J x=μ•x) (hy : endoGram J y=μ•y) :
    endoGram J (x-y)=μ•(x-y) := by rw [map_sub,hx,hy,smul_sub]

#print axioms top_mode_of_mass
#print axioms top_mode_plus
#print axioms top_mode_minus
end RobinFull
