import MZH8ResolventEstimate
import MZH8Variation
import MZSingleDatumFinal

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

theorem h8_embedding_norm_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (S : ℝ→V→L[ℂ] V) (hS : MZRawDyson.SemigroupOnPositive S) (hc : ∀ t≥0,∀ x, ‖S t x‖≤‖x‖) (x : V) :
    ‖singularEmbedding S hS hc x‖≤‖x‖ := by
  let v := semigroupLaplace S 1 x
  have hh := semigroupLaplace_positive_energy S hS.1 hc hS.2.2 hS.2.1 1 (by norm_num) x
  have hN := (Complex.re_le_norm (inner ℂ v x)).trans (norm_inner_le_norm v x)
  simp only [Complex.one_re,one_mul] at hh
  change ‖v‖^2 ≤ (inner ℂ v x).re at hh
  change ‖v‖≤‖x‖
  by_contra! hr
  exact (not_lt_of_ge (hh.trans hN)) (by rw [pow_two]; exact mul_lt_mul_of_pos_left hr ((norm_nonneg x).trans_lt hr))

theorem h8_strong_contraction_on_dense
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {D : Set V} (hD : Dense D) {α : Type*} {l : Filter α}
    (B : α→V→L[ℂ] V) (C : V→L[ℂ] V)
    (hB : ∀ a x, ‖B a x‖≤‖x‖) (hC : ∀ x, ‖C x‖≤‖x‖)
    (h : ∀ x∈D, Tendsto (fun a=>B a x) l (𝓝 (C x))) :
    ∀ x, Tendsto (fun a=>B a x) l (𝓝 (C x)) := by
  intro x
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (hD x) (ε/4) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (h y hy) (ε/4) (by positivity)] with a ha
  rw [dist_eq_norm] at hxy ha ⊢
  have hd₁ : ‖B a x-B a y‖≤‖x-y‖ := by rw [←map_sub]; exact hB _ _
  have hd₂ : ‖C y-C x‖≤‖x-y‖ := by rw [←map_sub,norm_sub_rev]; exact hC _
  have he := (norm_add_le (B a x-B a y+(B a y-C y)) (C y-C x)).trans
    (add_le_add_right (norm_add_le _ _) _)
  rw [show B a x-B a y+(B a y-C y)+(C y-C x)=B a x-C x by abel] at he
  linarith

theorem h8_uniform_contraction_on_compact
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {D : Set V} (hD : IsCompact D) {α : Type*} {l : Filter α}
    (B : α→V→L[ℂ] V) (C : V→L[ℂ] V)
    (hB : ∀ a x, ‖B a x‖≤‖x‖) (hC : ∀ x, ‖C x‖≤‖x‖)
    (h : ∀ x, Tendsto (fun a=>B a x) l (𝓝 (C x))) :
    ∀ ε>0, ∀ᶠ a in l, ∀ x∈D, ‖B a x-C x‖<ε := by
  classical
  intro ε hε
  obtain ⟨V₀,hfin,hcover⟩ := Metric.totallyBounded_iff.mp hD.totallyBounded (ε/4) (by positivity)
  have hh : ∀ᶠ a in l, ∀ y∈hfin.toFinset, ‖B a y-C y‖<ε/4 := by
    rw [eventually_all_finset]
    intro y _
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (h y) (ε/4) (by positivity)
  filter_upwards [hh] with a ha x hx
  obtain ⟨y,h⟩ := mem_iUnion.mp (hcover hx)
  obtain ⟨hy,hxy⟩ := mem_iUnion.mp h
  have hae := ha y (hfin.mem_toFinset.mpr hy)
  rw [Metric.mem_ball,dist_eq_norm] at hxy
  have hd₁ : ‖B a x-B a y‖≤‖x-y‖ := by rw [←map_sub]; exact hB _ _
  have hd₂ : ‖C y-C x‖≤‖x-y‖ := by rw [←map_sub,norm_sub_rev]; exact hC _
  have he := (norm_add_le (B a x-B a y+(B a y-C y)) (C y-C x)).trans
    (add_le_add_right (norm_add_le _ _) _)
  rw [show B a x-B a y+(B a y-C y)+(C y-C x)=B a x-C x by abel] at he
  linarith

set_option maxHeartbeats 1400000 in
theorem h8_actual_strong_resolvent
    (L : H→ₗ.[ℂ] H) (U : ℝ→H→L[ℂ] H) (J : E→ₗᵢ[ℂ] H)
    [(FeedbackState J).HasOrthogonalProjection] [CompleteSpace (FeedbackState J)]
    (hU : MZRawDyson.SemigroupOnPositive U) (hc : ∀ t≥0,∀ v, ‖U t v‖≤‖v‖)
    (hG : MZRawDyson.GeneratedBy L U)
    (hA : (MZYosida.rawCompression (FeedbackState J) L).IsClosable)
    (S : ℝ→FeedbackState J→L[ℂ] FeedbackState J) (hS : MZRawDyson.SemigroupOnPositive S)
    (hsg : MZRawDyson.GeneratedBy (MZYosida.rawCompression (FeedbackState J) L).closure S)
    (hSC : ∀ t≥0,∀ x, ‖S t x‖≤‖x‖)
    (F : ∀ a : Friction, H8Feedback U J a) :
    let B (a : Friction) := singularEmbedding (F a).S (F a).semigroup (F a).contract
    let C := singularEmbedding S hS hSC
    ∀ x, Tendsto (fun u : ℝ=> B (datumFriction u) x) atTop (𝓝 (C x)) := by
  intro B C
  let K := FeedbackState J
  let A₀ := MZYosida.rawCompression K L
  let R := range (fun y : A₀.domain => (y:K)-A₀ y)
  have hRD : Dense R := by
    intro x
    have hx : (C x,C x-x)∈A₀.closure.graph := by
      exact (hsg _ _).mpr (by simpa only [C,singularEmbedding,generatorLaplaceOne_apply,one_smul] using
        actual_laplace_generator_pair S hS.1 hSC hS.2.2 hS.2.1 (1:ℂ) (by norm_num) x)
    rw [← hA.graph_closure_eq_closure_graph] at hx
    let f : K×K→K := fun x=>x.1-x.2
    have hf : Continuous f := continuous_fst.sub continuous_snd
    have hCl : f (C x,C x-x)∈closure (f '' (A₀.graph : Set (K×K))) := image_closure_subset_closure_image hf ⟨_,hx,rfl⟩
    have hsub : f '' (A₀.graph : Set (K×K)) ⊆ R := by
      rintro z ⟨⟨y,v⟩,hG',he⟩
      obtain ⟨a,ha,hb⟩ := A₀.mem_graph_iff.mp hG'
      refine ⟨a,?_⟩
      change (a:K)=y at ha
      change A₀ a=v at hb
      change (a:K)-A₀ a=z
      rw [ha,hb,←he]
    exact (show f (C x,C x-x)=x by simp [f,sub_sub_cancel]) ▸ closure_mono hsub hCl
  apply h8_strong_contraction_on_dense hRD (fun u : ℝ=>B (datumFriction u)) C
    (fun u x=>h8_embedding_norm_le _ _ _ x) (h8_embedding_norm_le S hS hSC)
  rintro _ ⟨y,rfl⟩
  have hy : C ((y:K)-A₀ y)=(y:K) := by
    simpa only [C,singularEmbedding,generatorLaplaceOne_apply,one_smul] using
      actual_laplace_recovers_generator_pair S hS.1 hSC hS.2.2 hS.2.1 (1:ℂ) (by norm_num)
        ((hsg _ _).mp (show ((y:K),A₀ y)∈A₀.closure.graph by
          rw [← hA.graph_closure_eq_closure_graph]
          exact (Submodule.le_topologicalClosure _) (A₀.mem_graph y)))
  rw [hy,tendsto_iff_norm_sub_tendsto_zero]
  let c := ‖J.toContinuousLinearMap.adjoint (L ⟨(y.1:H),y.2⟩)‖
  have hrho : Tendsto (fun u : ℝ=> Real.sqrt (datumFriction u).1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_atTop.mp datumFriction_tendsto (b^2)] with u hu
    by_contra! hn
    have hp := Real.sqrt_nonneg (datumFriction u).1
    have hp₂ := Real.sq_sqrt (datumFriction u).2.le
    have hb := (sq_lt_sq₀ hp (hp.trans hn.le)).mpr hn
    linarith
  have hb : Tendsto (fun u : ℝ=>c/Real.sqrt (datumFriction u).1) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp hrho).const_mul c
  exact squeeze_zero (fun _=>norm_nonneg _) (fun u=>h8_feedback_resolvent_core
    L U J hU hc hG (datumFriction u) (F (datumFriction u)) y) hb

#print axioms h8_actual_strong_resolvent
end MZResidue
