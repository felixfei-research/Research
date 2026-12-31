import SteklovGenericPhysicalSpectrum
import EndoFiniteSpectralCut
noncomputable section
open Set Filter ContinuousLinearMap Metric
open scoped InnerProductSpace Topology
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
set_option linter.unusedSectionVars false

theorem steklov_approx_negative_plane {d : ℕ} (hd : 0<d) (D : Submodule ℝ E)
    (hDense : Dense (D:Set E)) (J : E→L[ℝ] F) (hJ : ∀ x,‖J x‖≤‖x‖)
    (v : Fin d→E) (hv : Orthonormal ℝ v) {c μ : ℝ} (hc : 0≤c) (hμ : c<μ)
    (hV : ∀ a : Fin d→ℝ,μ*(∑ i,(a i)^2)≤‖J (∑ i,a i • v i)‖^2) :
    ∃ w : Fin d→E,(∀ i,w i∈D) ∧ ∀ a : Fin d→ℝ,a≠0→
      c*‖∑ i,a i • w i‖^2<‖J (∑ i,a i • w i)‖^2 := by
  let C:=Real.sqrt c
  let U:=Real.sqrt μ
  have hC : 0≤C:=Real.sqrt_nonneg _
  have hU : C<U:=Real.sqrt_lt_sqrt hc hμ
  let ε:=(U-C)/(2*(1+C))
  have hε : 0<ε:=div_pos (sub_pos.mpr hU) (by positivity)
  have hGap : C*(1+ε)<U-ε := by
    have hE : ε*(2*(1+C))=U-C := (div_mul_cancel₀ _ (by positivity))
    nlinarith only [hE,hU]
  have hdR : 0<(d:ℝ):=by exact_mod_cast hd
  have hApp (i : Fin d) : ∃ w∈D,‖w-v i‖<ε/d := by
    have H:=Metric.mem_closure_iff.mp (hDense (v i)) (ε/d) (div_pos hε hdR)
    obtain ⟨w,hw,h⟩:=H
    exact ⟨w,hw,by rw [norm_sub_rev];simpa [dist_eq_norm] using h⟩
  choose w hw hW using hApp
  refine ⟨w,hw,?_⟩
  intro a ha
  let x:=∑ i,a i • v i
  let y:=∑ i,a i • w i
  have hX : ‖x‖^2=∑ i,(a i)^2 := endo_ortho_sum_norm hv a
  have hXp : 0<‖x‖ := by
    obtain ⟨i,hi⟩ : ∃ i,a i≠0 := by by_contra! H;exact ha (funext H)
    have H := (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun i _=>sq_nonneg (a i)) (Finset.mem_univ i))
    rw [←hX] at H
    exact lt_of_le_of_ne (norm_nonneg x) (by intro eq;rw [←eq] at H;norm_num at H)
  have hA (i : Fin d) : |a i|≤‖x‖ := by
    apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [sq_abs,hX]
    exact Finset.single_le_sum (fun i _=>sq_nonneg (a i)) (Finset.mem_univ i)
  have hDiff : ‖y-x‖≤ε*‖x‖ := by
    have e : y-x=∑ i,a i • (w i-v i) := by simp [x,y,smul_sub,Finset.sum_sub_distrib]
    rw [e]
    calc
      _ ≤ ∑ i,‖a i • (w i-v i)‖:=norm_sum_le _ _
      _ ≤ ∑ _i : Fin d,‖x‖*(ε/d) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (hA i) (hW i).le (norm_nonneg _) hXp.le
      _ = ε*‖x‖ := by simp;field_simp [hdR.ne']
  have hYX : ‖y‖≤(1+ε)*‖x‖ := by
    have H:=norm_sub_le_norm_sub_add_norm_sub y x (0:E)
    simp only [sub_zero] at H
    nlinarith only [H,hDiff]
  have hJX : U*‖x‖≤‖J x‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (hc.trans hμ.le),hX]
    exact hV a
  have hJY : (U-ε)*‖x‖≤‖J y‖ := by
    have H:=norm_sub_le_norm_sub_add_norm_sub (J x) (J y) (0:F)
    simp only [sub_zero,←map_sub] at H
    have H' := hJ (x-y)
    rw [norm_sub_rev x y] at H'
    have H'' := H'.trans hDiff
    nlinarith only [H,H'',hJX]
  have H : C*‖y‖<‖J y‖ :=
    (mul_le_mul_of_nonneg_left hYX hC).trans_lt
      ((by nlinarith only [mul_lt_mul_of_pos_right hGap hXp] : C*((1+ε)*‖x‖)<(U-ε)*‖x‖).trans_le hJY)
  have H2 := (sq_lt_sq₀ (by positivity : 0≤C*‖y‖) (norm_nonneg (J y))).2 H
  rw [mul_pow,Real.sq_sqrt hc] at H2
  exact H2
#print axioms steklov_approx_negative_plane
end SharpSteklov
