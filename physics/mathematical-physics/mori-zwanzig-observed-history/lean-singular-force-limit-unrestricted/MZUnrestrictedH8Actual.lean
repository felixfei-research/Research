import MZUnrestrictedH8Strong

open Set Filter MeasureTheory MZResidue
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "L2" => Lp E 2 (volume : Measure ℝ)

theorem h8_unrestricted_primitive_L2_bound (r : L2) (T t : ℝ) (ht : t∈Icc 0 T) :
    ‖MZRaw.prim (r:ℝ→E) t‖≤Real.sqrt T*‖r‖ := by
  have he := feedback_primitive_eq_on_horizon ht (extend_restrictHorizon_local T r)
  rw [← he]
  exact (primitive_norm_horizon T _ t ht).trans
    (mul_le_mul_of_nonneg_left (norm_restrictHorizon T r) (Real.sqrt_nonneg _))

theorem h8_unrestricted_primitive_uniform_comparison (q w : ℝ→H) (hq : Continuous q) (hw : Continuous w)
    {T t ε : ℝ} (ht : t∈Icc 0 T) (h : ∀ s∈Icc 0 T, ‖q s-w s‖≤ε) :
    ‖MZRaw.prim q t-MZRaw.prim w t‖≤t*ε := by
  rw [← feedback_primitive_sub_loc q w hq.locallyIntegrable hw.locallyIntegrable]
  unfold MZRaw.prim
  have hh : ∀ s∈uIoc (0:ℝ) t, ‖(q-w) s‖≤ε := by
    intro s hs
    have hs' := uIoc_subset_uIcc hs
    rw [uIcc_of_le ht.1] at hs'
    exact h s ⟨hs'.1,hs'.2.trans ht.2⟩
  have hm := intervalIntegral.norm_integral_le_of_norm_le_const hh
  simpa [abs_of_nonneg ht.1,mul_comm] using hm

theorem h8_unrestricted_force_coordinate_of_feedback
    (U : ℝ→H→L[ℂ] H) (J : E→ₗᵢ[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ x, ‖U t x‖≤‖x‖)
    (ρ : ℝ) (r : L2) (q : ℝ→H) (g : H)
    (h : OriginalFeedbackHistory U J ρ g 0 r q) (t : ℝ) (ht : 0≤t) :
    let B := singularEmbedding U hU hc
    B (J ((ρ:ℂ) • MZRaw.prim (r:ℝ→E) t)) =
      singularForceCoordinate B q g t+
        (B (J (MZRaw.prim (r:ℝ→E) t))-J (MZRaw.prim (r:ℝ→E) t)) := by
  intro B
  let j := J.toContinuousLinearMap
  let R := MZRaw.prim (r:ℝ→E) t
  let Q := MZRaw.prim q t
  have he := h.2.2.2.2.2 t ht
  have h0 : MZRaw.prim (0:ℝ→E) t=0 := intervalIntegral.integral_zero
  rw [h0,sub_zero,primitive_add_observed J t ht q _ h.1
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (locInt_interval _ h.2.2.1 0 t))] at he
  have hh := actual_laplace_recovers_generator_pair U hU.1 hc hU.2.2 hU.2.1 1 (by norm_num) he
  change B (1 • (Q+j R)-(q t-g+j ((ρ:ℂ) • R)))=Q+j R at hh
  rw [one_smul,map_sub,map_add B Q,map_add B (q t-g)] at hh
  unfold singularForceCoordinate
  change B (j ((ρ:ℂ) • R))=(B Q-Q-B (q t-g))+(B (j R)-j R)
  have eq : B (j ((ρ:ℂ) • R))=
      B Q+B (j R)-B (q t-g)-(B Q+B (j R)-(B (q t-g)+B (j ((ρ:ℂ) • R)))) := by abel
  rw [eq,hh]
  abel

end

set_option maxHeartbeats 1700000 in
theorem h8_unrestricted_actual_hidden_and_singular_force_uniform
    (L : H→ₗ.[ℂ] H) (U : ℝ→H→L[ℂ] H) (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
    (hU : MZRawDyson.SemigroupOnPositive U) (hc : ∀ t≥0,∀ v, ‖U t v‖≤‖v‖)
    (hG : MZRawDyson.GeneratedBy L U)
    (hA : (MZYosida.rawCompression K L).IsClosable)
    (S : ℝ→K→L[ℂ] K)
    (hS : MZRawDyson.SemigroupOnPositive S)
    (hsg : MZRawDyson.GeneratedBy (MZYosida.rawCompression K L).closure S)
    (T : ℝ) (hT : 0<T) (g : K) :
    ∃ (F : ∀ a : Friction, UnrestrictedH8Feedback K U a) (q : Friction → ℝ →ᵇ H) (r : Friction → Lp (Kᗮ : Type _) 2 (volume : Measure ℝ)),
      (∀ a,∀ t≥0, q a t=((F a).S t g:H)) ∧
      (∀ a, OriginalFeedbackHistory U (J K) a.1 (g:H) 0 (r a : ℝ → (Kᗮ : Type _)) (q a)) ∧
      let B := singularEmbedding U hU hc
      let w := fun t=>(S t g:H)
      (∀ ε>0,∀ᶠ u : ℝ in atTop,∀ t∈Icc 0 T,
        ‖(F (datumFriction u)).S t g-S t g‖<ε) ∧
      (∀ ε>0,∀ᶠ u : ℝ in atTop,∀ t∈Icc 0 T,
        ‖B ((J K) (((datumFriction u).1:ℂ) • MZRaw.prim (r (datumFriction u):ℝ→(Kᗮ : Type _)) t)) -
          singularForceCoordinate B w (g:H) t‖<ε) := by
  let F (a : Friction) := Classical.choice (unrestricted_h8_feedback_exists K L U a hG hU hc)
  choose q r hqa hr hR using fun a=>(F a).readout g
  let A := (MZYosida.rawCompression K L).closure
  have hSC := h8_dissipative_generated_contractive A hA.closure_isClosed S hS hsg
    (singular_minimum_graph_dissipative _ L U hc hU.2.1 hG hA)
  have hRes := h8_unrestricted_actual_strong_resolvent L U K hU hc hG hA S hS hsg hSC F
  have hOrb := h8_uniform_orbit_from_actual_resolvents A hA.closure_isClosed S hS hSC hsg
    (fun u : ℝ=>(F (datumFriction u)).S) (fun u=>(F (datumFriction u)).semigroup)
    (fun u=>(F (datumFriction u)).contract) hRes T hT g
  refine ⟨F,q,r,hqa,hR,hOrb,?_⟩
  let B := singularEmbedding U hU hc
  let w := fun t=>(S t g:H)
  intro ε hε
  let δ := ε/(4*(1+T))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hSrho : Tendsto (fun u : ℝ=>Real.sqrt (2*(datumFriction u).1)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_atTop.mp datumFriction_tendsto (b^2)] with u hu
    by_contra! h
    have hp := Real.sqrt_nonneg (2*(datumFriction u).1)
    have hh := (datumFriction u).2
    have hp₂ := Real.sq_sqrt (show 0≤2*(datumFriction u).1 by linarith)
    have hb := (sq_lt_sq₀ hp (hp.trans h.le)).mpr h
    linarith
  have htail : Tendsto (fun u : ℝ=>Real.sqrt T*‖g‖/Real.sqrt (2*(datumFriction u).1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp hSrho).const_mul (Real.sqrt T*‖g‖)
  filter_upwards [hOrb δ hδ,htail.eventually (gt_mem_nhds hδ)] with x hq hx t ht
  let a := datumFriction x
  let qₐ := q a
  let wc := fun t=>((feedbackOrbit S g t:K):H)
  let b := fun t=>((J K) (MZRaw.prim (r a:ℝ→(Kᗮ : Type _)) t):H)
  have hp : 0≤t := ht.1
  have hQ (s) (hs : s∈Icc 0 T) : ‖qₐ s-wc s‖≤δ := by
    rw [show qₐ s=((F a).S s g:H) from hqa a s hs.1]
    change ‖((F a).S s g:H)-((feedbackOrbit S g s:K):H)‖≤δ
    rw [h8_orbit_unfold S g s hs.1]
    exact (hq s hs).le
  have hqc : Continuous qₐ := (hR a).1
  have hwc : Continuous wc := K.subtypeL.continuous.comp (feedbackOrbit_continuous S hS.1 g)
  have hP := h8_unrestricted_primitive_uniform_comparison qₐ wc hqc hwc ht hQ
  have hW (s) (hs : s∈Icc 0 T) : wc s=w s := by
    change ((feedbackOrbit S g s:K):H)=(S s g:H)
    rw [h8_orbit_unfold S g s hs.1]
  have hWP : MZRaw.prim wc t=MZRaw.prim w t := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact hW s ⟨hs.1,hs.2.trans ht.2⟩
  have hb : ‖b t‖≤δ := by
    change ‖(J K) (MZRaw.prim (r a:ℝ→(Kᗮ : Type _)) t)‖≤δ
    rw [(J K).norm_map]
    have hn := (h8_unrestricted_primitive_L2_bound (r a) T t ht).trans
      (mul_le_mul_of_nonneg_left (hr a) (Real.sqrt_nonneg _))
    have hN : Real.sqrt T*(‖g‖/Real.sqrt (2*a.1)) < δ := by
      simpa only [mul_div_assoc,a] using hx
    exact hn.trans hN.le
  have he := h8_unrestricted_force_coordinate_of_feedback U (J K) hU hc a.1 (r a) qₐ g (hR a) t ht.1
  change ‖B ((J K) ((a.1:ℂ) • MZRaw.prim (r a:ℝ→(Kᗮ : Type _)) t))-singularForceCoordinate B w (g:H) t‖<ε
  rw [he]
  have hC := h8_embedding_norm_le U hU hc
  have hpp : ‖MZRaw.prim qₐ t-MZRaw.prim w t‖≤t*δ := by rwa [hWP] at hP
  have hqq : ‖qₐ t-w t‖≤δ := by simpa only [hW t ht] using hQ t ht
  have decomp : singularForceCoordinate B qₐ (g:H) t+(B (b t)-b t)-
      singularForceCoordinate B w (g:H) t =
      (B (MZRaw.prim qₐ t-MZRaw.prim w t)-(MZRaw.prim qₐ t-MZRaw.prim w t))-
        B (qₐ t-w t)+(B (b t)-b t) := by
    unfold singularForceCoordinate
    rw [map_sub B (MZRaw.prim qₐ t),map_sub B (qₐ t),map_sub B (qₐ t),map_sub B (w t)]
    simp only [MZRaw.prim, primitive]
    abel
  change ‖singularForceCoordinate B qₐ (g:H) t+(B (b t)-b t)-
      singularForceCoordinate B w (g:H) t‖<ε
  rw [decomp]
  have hZ : ‖B (MZRaw.prim qₐ t-MZRaw.prim w t)-(MZRaw.prim qₐ t-MZRaw.prim w t)‖≤2*t*δ :=
    (norm_sub_le _ _).trans (by linarith [hC (MZRaw.prim qₐ t-MZRaw.prim w t)])
  have hZ' : ‖B (b t)-b t‖≤2*δ := (norm_sub_le _ _).trans (by linarith [hC (b t)])
  let X := B (MZRaw.prim qₐ t-MZRaw.prim w t)-(MZRaw.prim qₐ t-MZRaw.prim w t)
  let Y := B (qₐ t-w t)
  let Z := B (b t)-b t
  have hTotal := (norm_add_le (X-Y) Z).trans (add_le_add_right (norm_sub_le X Y) ‖Z‖)
  have hsmall : (2*T+3)*δ<ε := by
    dsimp [δ]
    have heq : (2*T+3)*(ε/(4*(1+T)))=ε*(2*T+3)/(4*(1+T)) := by ring
    rw [heq,div_lt_iff₀ (by positivity : 0<4*(1+T))]
    nlinarith
  have hc' := (hC (qₐ t-w t)).trans hqq
  have hTδ := mul_le_mul_of_nonneg_right ht.2 hδ.le
  change ‖X‖≤2*t*δ at hZ
  change ‖Z‖≤2*δ at hZ'
  change ‖Y‖≤δ at hc'
  change ‖X-Y+Z‖<ε
  nlinarith

#print axioms h8_unrestricted_actual_hidden_and_singular_force_uniform
end MZFeedbackUnrestricted
