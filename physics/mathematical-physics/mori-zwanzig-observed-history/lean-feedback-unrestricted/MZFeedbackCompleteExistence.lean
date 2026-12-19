import MZFeedbackAssembleSeeds

open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction SchwartzMap
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
local notation "KF" => Lp (Kᗮ : Type _) 2 (volume : Measure ℝ)
local notation "BC" => ℝ →ᵇ H

theorem dist_controlled_limit {V A : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup A] [CompleteSpace A] (F : ℕ→V) {v : V} (hFt : Tendsto F atTop (𝓝 v))
    (p : ℕ → A) (c : ℝ) (hc : 0<c)
    (hp : ∀ n m,dist (p n) (p m)≤dist (F n) (F m)/c) :
    ∃ u,Tendsto p atTop (𝓝 u) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (Tendsto.cauchySeq hFt) (c*ε) (mul_pos hc hε)
  exact ⟨N,fun n hn m hm => (hp n m).trans_lt ((div_lt_iff₀ hc).mpr (by rw [mul_comm ε c]; exact hN n hn m hm))⟩

theorem forced_relation_exists
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ z,‖U t z‖≤‖z‖) (hLc : L.IsClosed) (hLd : MZYosida.Dissipative L)
    (R : H →L[ℂ] H) (ρ : ℝ) (hρ : 0<ρ)
    (hR : ∀ k : H, (R k,(ρ:ℂ) • R k-k) ∈ L.graph)
    (F₀ : KF) (hF₀ : Causal F₀) :
    ∃ (q : BC) (r : KF), FeedbackRel L (J K) ρ 0 F₀ q r ∧ ∀ t≤0,q t=0 := by
  obtain ⟨F,hFm,hFt⟩ := mem_closure_iff_seq_limit.mp (causal_positiveCore_closure F₀ hF₀)
  have hs (n : ℕ) : ∃ q : BC, ∃ r : KF, FeedbackRel L (J K) ρ 0 (F n) q r ∧
      ∀ t≤0,q t=0 := by
    obtain ⟨f,_,hn,he⟩ := hFm n
    rw [←he]
    exact smooth_forcing_relation K L U hgen hU hc hLc hLd R ρ hρ hR f hn
  choose q r hrel hcl using hs
  have hC (n m : ℕ) :
      ‖q n-q m‖≤‖F n-F m‖/Real.sqrt (2*ρ) ∧ ‖r n-r m‖≤‖F n-F m‖/ρ := by
    have hd := (hrel n).sub (hrel m)
    rw [sub_zero] at hd
    obtain ⟨hb,hr⟩ := hd.zero_initial_bounds hgen hU hc hρ
    refine ⟨(BoundedContinuousFunction.norm_le (by positivity)).mpr ?_,hr⟩
    intro t
    by_cases ht : 0≤t
    · exact hb t ht
    · simp [hcl n t (le_of_lt (not_le.mp ht)),hcl m t (le_of_lt (not_le.mp ht))]
      positivity
  obtain ⟨q₀,r₀,hq₀,hr₀,hh⟩ :
      ∃ (q₀ : BC) (r₀ : KF), Tendsto q atTop (𝓝 q₀) ∧ Tendsto r atTop (𝓝 r₀) ∧
        FeedbackRel L (J K) ρ 0 F₀ q₀ r₀ := by
    obtain ⟨v,hv⟩ := dist_controlled_limit F hFt (q : ℕ → BC) (Real.sqrt (2*ρ)) (by positivity)
      (fun n m => by simpa only [dist_eq_norm] using (hC n m).1)
    obtain ⟨p,hp⟩ := dist_controlled_limit F hFt (r : ℕ → KF) ρ hρ (fun n m => by simpa only [dist_eq_norm] using (hC n m).2)
    exact ⟨v,p,hv,hp,FeedbackRel.limit L hLc (J K) ρ (fun _=>0) F q r
      tendsto_const_nhds hFt hv hp hrel⟩
  refine ⟨q₀,r₀,hh,fun t ht=>?_⟩
  have hq : Tendsto (fun n => q n t) atTop (𝓝 (q₀ t)) :=
    BoundedContinuousFunction.continuous_eval_const.continuousAt.tendsto.comp hq₀
  exact tendsto_nhds_unique hq (tendsto_const_nhds.congr (fun n => (hcl n t ht).symm))


theorem initial_relation_exists
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ z,‖U t z‖≤‖z‖) (hLc : L.IsClosed)
    (R : H →L[ℂ] H) (ρ : ℝ) (hρ : 0<ρ)
    (hR : ∀ k : H, (R k,(ρ:ℂ) • R k-k) ∈ L.graph)
    (hd : MZYosida.Dissipative (compressed K R ρ))
    (hs : Function.Surjective (MZYosida.shift (compressed K R ρ) ρ))
    (hAg : (compressed K R ρ).graph = graph K R ρ)
    (g : K) :
    ∃ (q : BC) (r : KF), FeedbackRel L (J K) ρ (g:H) 0 q r ∧
      ∀ t, q t=((MZYosida.clampedOrbit (compressed K R ρ) hd hρ hs g t:K):H) := by
  let A := compressed K R ρ
  have hdense := MZYosida.dense_domain_of_range A hd hρ hs
  obtain ⟨x,hx,hxt⟩ := mem_closure_iff_seq_limit.mp (hdense g)
  let X : ℕ → A.domain := fun n => ⟨x n,hx n⟩
  have hhead (n : ℕ) : ∃ (q : BC) (r : KF), FeedbackRel L (J K) ρ (x n:H) 0 q r ∧
      ∀ t, q t=((MZYosida.clampedOrbit A hd hρ hs (x n) t:K):H) :=
    domain_initial_relation K L U hgen hU hc hLc R ρ hρ hR hd hs hAg (X n)
  choose q r hrel ho using hhead
  let cg := MZYosida.clampedOrbit A hd hρ hs g
  let c : C(ℝ,H) := ⟨fun t => (cg t:H),continuous_subtype_val.comp (MZYosida.clampedOrbit_cont A hd hρ hs g)⟩
  have hb (t : ℝ) : ‖cg t‖≤‖g‖ := by
    exact MZYosida.limitS_contract A hd hρ hs g (le_max_right t 0)
  let q₀ : BC := BoundedContinuousFunction.mkOfBound c (‖g‖+‖g‖)
    (fun s t => by
      change dist (cg s:H) (cg t:H) ≤ _
      rw [dist_eq_norm]
      exact (norm_sub_le ((cg s):H) ((cg t):H)).trans (add_le_add (hb s) (hb t)))
  have hv (t : ℝ) : q₀ t=(cg t:H) := rfl
  have hq : Tendsto q atTop (𝓝 q₀) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _=>norm_nonneg _) ?_ ((tendsto_iff_norm_sub_tendsto_zero.mp hxt))
    intro n
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro t
    simp only [BoundedContinuousFunction.sub_apply,ho n t,hv t]
    change ‖MZYosida.limitS A hd hρ hs (max t 0) (x n) -
      MZYosida.limitS A hd hρ hs (max t 0) g‖≤‖x n-g‖
    rw [←map_sub]
    exact MZYosida.limitS_contract A hd hρ hs _ (le_max_right t 0)
  have hrC : CauchySeq r := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hd0 : 0<Real.sqrt (2*ρ) := by positivity
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (Tendsto.cauchySeq hxt)
      (Real.sqrt (2*ρ)*ε) (mul_pos hd0 hε)
    refine ⟨N,fun n hn m hm => ?_⟩
    have hdif := (hrel n).sub (hrel m)
    rw [sub_zero] at hdif
    have hh := (hdif.zero_forcing_bounds hgen hU hc hρ).2
    rw [dist_eq_norm]
    apply hh.trans_lt
    apply (div_lt_iff₀ hd0).mpr
    rw [mul_comm ε]
    simpa only [dist_eq_norm,Submodule.coe_sub] using hN n hn m hm
  obtain ⟨r₀,hr₀⟩ := cauchySeq_tendsto_of_complete hrC
  exact ⟨q₀,r₀,FeedbackRel.limit L hLc (J K) ρ (fun n => (x n:H)) (fun _=>0) q r
    (continuous_subtype_val.continuousAt.tendsto.comp hxt) tendsto_const_nhds hq hr₀ hrel,hv⟩

end MZFeedbackUnrestricted
