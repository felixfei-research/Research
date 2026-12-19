import MZFeedbackRelEstimates
import MZFeedbackSeedHistory

open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction SchwartzMap
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L2" => Lp E 2 (volume : Measure ℝ)
local notation "BC" => ℝ →ᵇ H

theorem history_prim_eq_of_ae_pos {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {g h : ℝ → A} (heq : g =ᵐ[volume.restrict (Ioi (0:ℝ))] h)
    (t : ℝ) (ht : 0≤t) : MZRaw.prim g t=MZRaw.prim h t := by
  unfold MZRaw.prim
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  exact integral_congr_ae (heq.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)))

theorem bounded_history_rel
    {L : H →ₗ.[ℂ] H} {U : ℝ → H →L[ℂ] H} (hgen : MZRawDyson.GeneratedBy L U)
    {J : E →ₗᵢ[ℂ] H} {ρ : ℝ} {g : H} {F p : L2}
    {f r : ℝ → E} {q : ℝ → H} (B : ℝ)
    (h : OriginalFeedbackHistory U J ρ g f r q) (hB : ∀ t≥0,‖q t‖≤B)
    (hp : Causal p) (hpr : p =ᵐ[volume.restrict (Ioi (0:ℝ))] r)
    (hF : F =ᵐ[volume.restrict (Ioi (0:ℝ))] f) :
    ∃ v : BC, FeedbackRel L J ρ g F v p ∧ (∀ t≥0,v t=q t) ∧
      (∀ t≤0,v t=g) := by
  let c : C(ℝ,H) := ⟨fun t => q (max t 0),h.1.comp (continuous_id.max continuous_const)⟩
  let v := BoundedContinuousFunction.mkOfBound c (B+B) (by
    intro s t
    change dist (q (max s 0)) (q (max t 0))≤B+B
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hB _ (le_max_right _ _)) (hB _ (le_max_right _ _))))
  have hev (t : ℝ) (ht : 0≤t) : v t=q t := by change q (max t 0)=q t; rw [max_eq_left ht]
  have hev0 (t : ℝ) (ht : t≤0) : v t=g := by change q (max t 0)=g; rw [max_eq_right ht,h.2.1]
  refine ⟨v,⟨hev0 0 le_rfl,fun t => ?_,hp,?_⟩,hev,hev0⟩
  · exact h.2.2.2.2.1 (max t 0)
  · intro t ht
    have hi (a : ℝ → E) (ha : LocallyIntegrable a volume) :
        IntervalIntegrable (fun s => J (a s)) volume 0 t :=
      intervalIntegrable_iff.mpr (J.toContinuousLinearMap.integrable_comp
        (intervalIntegrable_iff.mp (locInt_interval _ ha 0 t)))
    have hvp : bcfPrimitive t ht v=MZRaw.prim q t := by
      rw [bcfPrimitive_apply t ht]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact hev s hs.1
    have hpa := history_prim_eq_of_ae_pos hpr t ht
    have hFa := history_prim_eq_of_ae_pos hF t ht
    rw [hvp,l2Primitive_apply t ht,l2Primitive_apply t ht,hpa,hFa,hev t ht]
    have hga := (hgen _ _).mpr (h.2.2.2.2.2 t ht)
    convert hga using 1
    apply Prod.ext
    · change MZRaw.prim q t + J (MZRaw.prim r t) = MZRaw.prim (fun s=>q s+J (r s)) t
      unfold MZRaw.prim
      have hj := J.toContinuousLinearMap.intervalIntegral_comp_comm
        (locInt_interval _ h.2.2.1 0 t)
      rw [intervalIntegral.integral_add (h.1.intervalIntegrable _ _) (hi _ h.2.2.1)]
      change _ + J.toContinuousLinearMap (∫ s in (0:ℝ)..t, r s) = _ + (∫ s in (0:ℝ)..t, J.toContinuousLinearMap (r s))
      rw [hj]
    · rfl


variable (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
local notation "KF" => Lp (Kᗮ : Type _) 2 (volume : Measure ℝ)

theorem domain_initial_relation
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ z,‖U t z‖≤‖z‖) (hLc : L.IsClosed)
    (R : H →L[ℂ] H) (ρ : ℝ) (hρ : 0<ρ)
    (hR : ∀ k : H, (R k,(ρ:ℂ) • R k-k) ∈ L.graph)
    (hd : MZYosida.Dissipative (compressed K R ρ))
    (hs : Function.Surjective (MZYosida.shift (compressed K R ρ) ρ))
    (hAg : (compressed K R ρ).graph=graph K R ρ)
    (g : (compressed K R ρ).domain) :
    ∃ (q : BC) (r : KF), FeedbackRel L (J K) ρ (g:H) 0 q r ∧
      ∀ t, q t=((MZYosida.clampedOrbit (compressed K R ρ) hd hρ hs (g:K) t:K):H) := by
  let A := compressed K R ρ
  let q := MZYosida.clampedOrbit A hd hρ hs (g:K)
  have hq := MZYosida.clampedOrbit_cont A hd hρ hs (g:K)
  have hq0 : q 0=(g:K) :=
    (MZYosida.clampedOrbit_agree A hd hρ hs _ le_rfl).trans (MZYosida.limitS_zero A hd hρ hs _)
  obtain ⟨r,hr,hrperp,hgr⟩ := smooth_initial_feedback K L hLc R ρ hρ hR hd hs hAg g
  obtain ⟨r₀,hr₀,hhist⟩ := seed_history K L U hgen ρ q r (fun _=>0)
    hq hr continuous_const hrperp (fun t ht => by
      have h := hgr t ht
      change (MZRaw.prim (fun s => (q s:H)+r s) t, (q t:H)-(g:H)+(ρ:ℂ) • MZRaw.prim r t) ∈ L.graph at h
      simpa [hq0,MZRaw.prim] using h)
  rw [hq0] at hhist
  have hI (t : ℝ) (ht : 0≤t) : (∫ s in (0:ℝ)..t, ‖r₀ s‖^2)≤‖(g:H)‖^2/(2*ρ) := by
    have he := original_feedback_history_energy_H2 U (J K) hc hU.2.1 ρ t hρ ht
      (g:H) (fun s => (q s:H)) r₀ 0 hhist.1 hhist.2.1 hhist.2.2.2.2.1
      hr₀.locallyIntegrable locallyIntegrable_zero (hr₀.norm.pow 2).locallyIntegrable
      (by simpa only [Pi.zero_apply,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)] using
        (locallyIntegrable_zero : LocallyIntegrable (0 : ℝ → ℝ) volume)) hhist.2.2.2.2.2
    apply (le_div_iff₀ (show 0<2*ρ by positivity)).mpr
    simp only [Pi.zero_apply,inner_zero_right,Complex.zero_re,mul_zero,
      intervalIntegral.integral_zero,add_zero] at he
    linarith only [he,sq_nonneg ‖(q t:H)‖]
  obtain ⟨p,hp,hpr,_⟩ := feedbackLp_of_uniform_sq_bound r₀ hr₀.locallyIntegrable
    (hr₀.norm.pow 2).locallyIntegrable (‖(g:H)‖^2/(2*ρ)) hI
  have hb (t : ℝ) (ht : 0≤t) : ‖(q t:H)‖≤‖(g:H)‖ := by
    change ‖q t‖≤‖(g:K)‖
    unfold q
    rw [MZYosida.clampedOrbit_agree A hd hρ hs _ ht]
    exact MZYosida.limitS_contract A hd hρ hs _ ht
  obtain ⟨v,hv,hva,hv₀⟩ := bounded_history_rel hgen ‖(g:H)‖ hhist hb hp hpr
    ((Lp.coeFn_zero (Kᗮ : Type _) 2 volume : ((0:KF):ℝ → (Kᗮ : Type _))=ᵐ[volume] 0).filter_mono (ae_mono Measure.restrict_le_self))
  refine ⟨v,p,hv,fun t=>?_⟩
  by_cases ht : 0≤t
  · exact hva t ht
  · rw [hv₀ t (le_of_lt (not_le.mp ht))]
    change (g:H)=(q t:H)
    have he : q t=q 0 := by unfold q MZYosida.clampedOrbit; simp [max_eq_right (le_of_lt (not_le.mp ht))]
    rw [he,hq0]

theorem derivative_vanish_left {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f f' : ℝ → A} (hd : ∀ t,HasDerivAt f (f' t) t) (hn : ∀ t≤0,f t=0) (t : ℝ) (ht : t≤0) :
    f' t=0 := by
  have he : HasDerivWithinAt f 0 (Iic (0:ℝ)) t :=
    (hasDerivWithinAt_const t (Iic 0) (0:A)).congr (fun s hs => hn s hs) (hn t ht)
  have hu : UniqueDiffWithinAt ℝ (Iic (0:ℝ)) t := by
    rcases ht.lt_or_eq with h | rfl
    · exact uniqueDiffWithinAt_of_mem_nhds (Iic_mem_nhds h)
    · exact uniqueDiffWithinAt_Iic 0
  exact ((hd t).hasDerivWithinAt.derivWithin hu).symm.trans (he.derivWithin hu)

theorem smooth_forcing_relation
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ z,‖U t z‖≤‖z‖) (hLc : L.IsClosed) (hLd : MZYosida.Dissipative L)
    (R : H →L[ℂ] H) (ρ : ℝ) (hρ : 0<ρ)
    (hR : ∀ k : H, (R k,(ρ:ℂ) • R k-k) ∈ L.graph)
    (f : 𝓢(ℝ,↥Kᗮ)) (hn : ∀ t≤0,f t=0) :
    ∃ (q : BC) (r : KF), FeedbackRel L (J K) ρ 0 (f.toLp 2 volume) q r ∧
      ∀ t≤0,q t=0 := by
  let d := SchwartzMap.derivCLM ℂ f
  let dd := SchwartzMap.derivCLM ℂ d
  have hd (t : ℝ) : HasDerivAt f (d t) t := by simpa [d,SchwartzMap.derivCLM_apply] using f.differentiableAt.hasDerivAt
  have hdd (t : ℝ) : HasDerivAt d (dd t) t := by simpa [dd,SchwartzMap.derivCLM_apply] using d.differentiableAt.hasDerivAt
  have hdn := derivative_vanish_left hd hn
  have hddn := derivative_vanish_left hdd hdn
  let j := (J K).toContinuousLinearMap
  have h₁ (t : ℝ) : HasDerivAt (fun s=>j (f s)) (j (d t)) t :=
    (j.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)
  have h₂ (t : ℝ) : HasDerivAt (fun s=>j (d s)) (j (dd t)) t :=
    (j.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hdd t)
  obtain ⟨q,r,hq,hr,hq0,hperp,hg⟩ := smooth_zero_initial_feedback K L hLd hLc R ρ hρ hR
    (fun t => j (f t)) (fun t => j (d t)) (fun t => j (dd t)) (fun t => (f t).property)
    (j.continuous.comp f.continuous) (j.continuous.comp d.continuous) (j.continuous.comp dd.continuous)
    h₁ h₂ (fun t ht=>by exact congrArg j (hn t ht) |>.trans (map_zero j)) (fun t ht=>by exact congrArg j (hdn t ht) |>.trans (map_zero j))
    (fun t ht=>by exact congrArg j (hddn t ht) |>.trans (map_zero j))
  obtain ⟨r₀,hr₀,hh⟩ := seed_history K L U hgen ρ q r f hq hr f.continuous hperp
    (fun t ht=>by simpa [hq0,j,J] using hg t ht)
  rw [hq0,Submodule.coe_zero] at hh
  let F := f.toLp 2 volume
  have hf : (F : ℝ → ↥Kᗮ)=ᵐ[volume.restrict (Ioi (0:ℝ))] f :=
    (f.memLp 2 volume).coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self)
  have hh' := hh.force_primitive_congr (lp_locally_integrable F)
    (fun t ht => (history_prim_eq_of_ae_pos hf t ht).symm)
  obtain ⟨hb,p,hp,hpr,_⟩ := original_feedback_zero_initial_H3 hρ hc hU.2.1 hh'
    (hr₀.norm.pow 2).locallyIntegrable
  obtain ⟨v,hv,_,hv0⟩ := bounded_history_rel hgen (‖F‖/Real.sqrt (2*ρ)) hh hb hp hpr hf
  exact ⟨v,p,hv,hv0⟩

end MZFeedbackUnrestricted
