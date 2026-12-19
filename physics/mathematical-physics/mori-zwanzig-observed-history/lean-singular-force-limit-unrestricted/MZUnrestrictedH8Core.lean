import MZUnrestrictedH8Laplace

open Set Filter MeasureTheory MZResidue
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure UnrestrictedH8Feedback (K : Submodule ℂ H) [CompleteSpace K]
    [K.HasOrthogonalProjection] (U : ℝ→H→L[ℂ] H) (a : Friction) where
  S : ℝ→K→L[ℂ] K
  semigroup : MZRawDyson.SemigroupOnPositive S
  contract : ∀ t≥0,∀ z, ‖S t z‖≤‖z‖
  readout : ∀ g : K, ∃ (q : ℝ →ᵇ H) (r : Lp (Kᗮ : Type _) 2 (volume : Measure ℝ)),
    (∀ t≥0,q t=(S t g:H)) ∧ ‖r‖≤‖g‖/Real.sqrt (2*a.1) ∧
    OriginalFeedbackHistory U (J K) a.1 (g:H) 0 (r : ℝ → (Kᗮ : Type _)) q

theorem unrestricted_h8_feedback_exists
    (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
    (L : H→ₗ.[ℂ] H) (U : ℝ→H→L[ℂ] H) (a : Friction)
    (hG : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ v, ‖U t v‖≤‖v‖) : Nonempty (UnrestrictedH8Feedback K U a) := by
  obtain ⟨S,_,_,hS,hSC,_,_,_,hr⟩ := original_unrestricted_feedback K L U hG hU hc a.1 a.2
  refine ⟨⟨S,hS,hSC,?_⟩⟩
  intro g
  obtain ⟨q,r,hq,hR,hrel,_⟩ := hr g
  refine ⟨q,r,hq,hR,?_⟩
  exact (hrel.history hG).force_primitive_congr locallyIntegrable_zero
    (fun _ _ => intervalIntegral.integral_congr_ae ((Lp.coeFn_zero _ _ _).mono (fun _ hs _=>hs)))

set_option maxHeartbeats 1500000 in
theorem h8_unrestricted_feedback_resolvent_core
    (L : H→ₗ.[ℂ] H) (U : ℝ→H→L[ℂ] H) (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
    (hU : MZRawDyson.SemigroupOnPositive U) (hc : ∀ t≥0,∀ v, ‖U t v‖≤‖v‖)
    (hG : MZRawDyson.GeneratedBy L U) (a : Friction) (D : UnrestrictedH8Feedback K U a)
    (y : (MZYosida.rawCompression K L).domain) :
    let g := (y:K)-MZYosida.rawCompression K L y
    let B := generatorLaplaceOne D.S D.semigroup.1 D.contract D.semigroup.2.2 D.semigroup.2.1
    ‖B g-(y:K)‖≤‖(J K).toContinuousLinearMap.adjoint (L ⟨(y.1:H),y.2⟩)‖/Real.sqrt a.1 := by
  intro g B
  let j := (J K).toContinuousLinearMap
  let p := j.adjoint
  let z : L.domain := ⟨(y.1:H),y.2⟩
  let x : H := (B g : H)-(y.1:H)
  obtain ⟨q,r,hqa,hr,h⟩ := D.readout g
  let R := vectorLaplace (r:ℝ→(Kᗮ : Type _)) 1
  have hqB (t) (ht : 0≤t) : ‖q t‖≤‖g‖ := (by rw [hqa t ht]; exact D.contract t ht g)
  have hL := h8_unrestricted_initialized_feedback_laplace_graph U (J K) hU hc a.1 (g:H) r (q:ℝ→H) ‖g‖ hqB h
  have hQ : vectorLaplace (q:ℝ→H) 1=(B g:H) := by
    have hl := laplace_integrable D.S D.semigroup.1 D.contract (1:ℂ) (by norm_num) g
    have hint := (weightedLaplace_clm K.subtypeL 1 (fun t=>D.S t g) hl).2
    change vectorLaplace (q:ℝ→H) 1=K.subtypeL (vectorLaplace (fun t=>D.S t g) 1)
    rw [←hint]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi 0) measurableSet_Ioi] with t ht
    change Complex.exp (-(1:ℂ)*(t:ℂ)) • q t = _
    rw [hqa t ht.le]
    rfl
  change InGeneratorGraph U (vectorLaplace q 1+j R) (vectorLaplace q 1-(g:H)+j ((a.1:ℂ) • R)) at hL
  rw [hQ] at hL
  have hy := (hG _ _).mp (L.mem_graph z)
  have hv := generatorGraph_sub_smul U hL hy (1:ℝ)
  rw [one_smul,one_smul] at hv
  have hLy : (MZYosida.rawCompression K L y:H)=L z-j (p (L z)) := by
    rw [MZYosida.raw_apply_coe]
    have hh : (J K) (p (L z))=Kᗮ.starProjection (L z) := by
      change (((Kᗮ.subtypeL).adjoint (L z) : Kᗮ):H)=_
      rw [Submodule.adjoint_subtypeL]
      rfl
    change K.starProjection (L z)=L z-(J K) (p (L z))
    rw [hh,K.starProjection_orthogonal_val]
    abel
  have hgm : (g:H)=(y.1:H)-(L z-j (p (L z))) := by
    change (y.1:H)-(MZYosida.rawCompression K L y:H)=_
    rw [hLy]
  have xx : (B g:H)+j R-(z:H)=x+j R := by dsimp only [x,z]; abel
  have yy : (B g:H)-(g:H)+j ((a.1:ℂ) • R)-L z=x+j ((a.1:ℂ) • R-p (L z)) := by
    rw [hgm,map_sub j ((a.1:ℂ) • R)]
    dsimp only [x]
    abel
  rw [xx,yy] at hv
  have hpX : p x=0 := by
    unfold x
    have h1 : p (B g:H)=0 := J_adj_on_K K (B g)
    have h2 : p (y.1:H)=0 := J_adj_on_K K y.1
    rw [map_sub,h1,h2,sub_zero]
  have hai := generatorGraph_dissipative U hc hU.2.1 hv
  have Hx (v : (Kᗮ : Type _)) : inner ℂ x (j v)=0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left,hpX,inner_zero_left]
  have Hx' (v : (Kᗮ : Type _)) : inner ℂ (j v) x=0 := by
    rw [← inner_conj_symm, Hx, map_zero]
  rw [inner_add_left,inner_add_right x,inner_add_right (j R),Hx,Hx',add_zero,zero_add,
    show inner ℂ (j R) (j ((a.1:ℂ) • R-p (L z))) =
      inner ℂ R ((a.1:ℂ) • R-p (L z)) from (J K).inner_map_map _ _] at hai
  rw [inner_sub_right R,inner_smul_right R,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hai
  have hnorm : (inner ℂ R (p (L z))).re≤‖R‖*‖p (L z)‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hineq : ‖x‖^2+a.1*‖R‖^2≤‖R‖*‖p (L z)‖ := by
    have hpx : ((‖x‖:ℂ)^2).re=‖x‖^2 := by simp [pow_two,Complex.mul_re]
    have hpR : ((‖R‖:ℂ)^2).re=‖R‖^2 := by simp [pow_two,Complex.mul_re]
    change (((‖x‖:ℂ)^2)+((a.1:ℂ)*((‖R‖:ℂ)^2)-inner ℂ R (p (L z)))).re≤0 at hai
    simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hpx,hpR] at hai
    linarith
  have hp : 0<a.1 := a.2
  have hR : a.1*‖R‖≤‖p (L z)‖ := by
    by_cases hz : ‖R‖=0
    · simp [hz]
    · have h := (le_of_not_gt fun hh => (not_lt_of_ge hineq) (by
        have hM := mul_lt_mul_of_pos_left hh (lt_of_le_of_ne (norm_nonneg R) (Ne.symm hz))
        nlinarith [sq_nonneg ‖x‖]) : a.1*‖R‖≤‖p (L z)‖)
      exact h
  have hp' : 0<Real.sqrt a.1 := Real.sqrt_pos.2 hp
  have hsq := Real.sq_sqrt hp.le
  have he : ‖x‖≤‖p (L z)‖/Real.sqrt a.1 := by
    apply (le_div_iff₀ hp').mpr
    by_contra! hn
    have hn' := (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hp'.le)).mpr hn
    rw [mul_pow,hsq] at hn'
    have hX : ‖x‖^2 ≤ ‖R‖*‖p (L z)‖ := by nlinarith [mul_nonneg hp.le (sq_nonneg ‖R‖)]
    have hT := mul_le_mul_of_nonneg_right hR (norm_nonneg (p (L z)))
    nlinarith [mul_le_mul_of_nonneg_left hX hp.le]
  exact he

#print axioms h8_unrestricted_feedback_resolvent_core
end MZFeedbackUnrestricted
