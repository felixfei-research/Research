import MZH8FeedbackResolvent

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => Lp E 2 (volume : Measure ℝ)

theorem h8_feedback_star_projection (J : E→ₗᵢ[ℂ] H) [(FeedbackState J).HasOrthogonalProjection]
    (y : H) : (FeedbackState J).starProjection y=y-J (J.toContinuousLinearMap.adjoint y) := by
  apply (FeedbackState J).eq_starProjection_of_mem_of_inner_eq_zero
  · exact feedbackOrthogonalProjection_orthogonal J _
  · intro v hv
    have hp : J.toContinuousLinearMap.adjoint v=0 := hv
    have he : y-(y-J (J.toContinuousLinearMap.adjoint y))=J (J.toContinuousLinearMap.adjoint y) := by abel
    rw [he]
    change inner ℂ (J.toContinuousLinearMap (J.toContinuousLinearMap.adjoint y)) v=0
    rw [← ContinuousLinearMap.adjoint_inner_right,hp,inner_zero_right]

structure H8Feedback (U : ℝ→H→L[ℂ] H) (J : E→ₗᵢ[ℂ] H) (a : Friction) where
  S : ℝ→FeedbackState J→L[ℂ] FeedbackState J
  semigroup : MZRawDyson.SemigroupOnPositive S
  contract : ∀ t≥0,∀ z, ‖S t z‖≤‖z‖
  readout : ∀ g : FeedbackState J, ∃ r : L2, ‖r‖≤‖g‖/Real.sqrt (2*a.1) ∧
    OriginalFeedbackHistory U J a.1 (g:H) 0 r (fun t=>(S t g:H))

theorem h8_feedback_exists (U : ℝ→H→L[ℂ] H) (J : E→ₗᵢ[ℂ] H) (a : Friction)
    (hU : MZRawDyson.SemigroupOnPositive U) (hc : ∀ t≥0,∀ v, ‖U t v‖≤‖v‖) :
    Nonempty (H8Feedback U J a) := by
  obtain ⟨S,hS,hcon,h0,hu,hr⟩ := original_feedback_hidden_contraction_semigroup U J hU.1 hc hU.2.2 hU.2.1 a.1 a.2
  exact ⟨⟨S,⟨fun z=>(hcon z).continuousOn,h0,hu⟩,
    (fun t _ z=>(S t).le_opNorm z |>.trans (by nlinarith [mul_le_mul_of_nonneg_right (hS t) (norm_nonneg z)])),
    (fun z=> by obtain ⟨r,_,hb,hF⟩ := hr z; exact ⟨r,hb,hF⟩)⟩⟩

set_option maxHeartbeats 1500000 in
theorem h8_feedback_resolvent_core
    (L : H→ₗ.[ℂ] H) (U : ℝ→H→L[ℂ] H) (J : E→ₗᵢ[ℂ] H)
    [(FeedbackState J).HasOrthogonalProjection] [CompleteSpace (FeedbackState J)]
    (hU : MZRawDyson.SemigroupOnPositive U) (hc : ∀ t≥0,∀ v, ‖U t v‖≤‖v‖)
    (hG : MZRawDyson.GeneratedBy L U) (a : Friction) (D : H8Feedback U J a)
    (y : (MZYosida.rawCompression (FeedbackState J) L).domain) :
    let g := (y:FeedbackState J)-MZYosida.rawCompression (FeedbackState J) L y
    let B := generatorLaplaceOne D.S D.semigroup.1 D.contract D.semigroup.2.2 D.semigroup.2.1
    ‖B g-(y:FeedbackState J)‖≤‖J.toContinuousLinearMap.adjoint (L ⟨(y.1:H),y.2⟩)‖/Real.sqrt a.1 := by
  intro g B
  let K := FeedbackState J
  let j := J.toContinuousLinearMap
  let p := j.adjoint
  let z : L.domain := ⟨(y.1:H),y.2⟩
  let q := fun t => (D.S t g : H)
  let x : H := (B g : H)-(y.1:H)
  obtain ⟨r,hr,h⟩ := D.readout g
  let R := vectorLaplace (r:ℝ→E) 1
  have hqB (t) (ht : 0≤t) : ‖q t‖≤‖g‖ := D.contract t ht g
  have hL := h8_actual_initialized_feedback_laplace_graph U J hU hc a.1 (g:H) r q ‖g‖ hqB h
  have hQ : vectorLaplace q 1=(B g:H) := by
    exact (weightedLaplace_clm K.subtypeL 1 (fun t=>D.S t g)
      (h8_weight_q_integrable _ (by
        exact h.1.subtype_mk (fun t => (D.S t g).property))
        ‖g‖ (fun t ht=>D.contract t ht g))).2
  change InGeneratorGraph U (vectorLaplace q 1+j R) (vectorLaplace q 1-(g:H)+j ((a.1:ℂ) • R)) at hL
  rw [hQ] at hL
  have hy := (hG _ _).mp (L.mem_graph z)
  have hv := generatorGraph_sub_smul U hL hy (1:ℝ)
  rw [one_smul,one_smul] at hv
  have hLy : (MZYosida.rawCompression K L y:H)=L z-j (p (L z)) := by
    rw [MZYosida.raw_apply_coe,h8_feedback_star_projection J]
    rfl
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
    have h1 : p (B g:H)=0 := (B g).property
    have h2 : p (y.1:H)=0 := y.1.property
    rw [map_sub,h1,h2,sub_zero]
  have hai := generatorGraph_dissipative U hc hU.2.1 hv
  have Hx (v : E) : inner ℂ x (j v)=0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left,hpX,inner_zero_left]
  have Hx' (v : E) : inner ℂ (j v) x=0 := by
    rw [← inner_conj_symm, Hx, map_zero]
  rw [inner_add_left,inner_add_right x,inner_add_right (j R),Hx,Hx',add_zero,zero_add,
    show inner ℂ (j R) (j ((a.1:ℂ) • R-p (L z))) =
      inner ℂ R ((a.1:ℂ) • R-p (L z)) from J.inner_map_map _ _] at hai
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

#print axioms h8_feedback_resolvent_core
end MZResidue
