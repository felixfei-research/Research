import MZUnrestrictedH8Core

open Set Filter MeasureTheory MZResidue
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
set_option maxHeartbeats 1400000 in
theorem h8_unrestricted_actual_strong_resolvent
    (L : H→ₗ.[ℂ] H) (U : ℝ→H→L[ℂ] H) (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
    (hU : MZRawDyson.SemigroupOnPositive U) (hc : ∀ t≥0,∀ v, ‖U t v‖≤‖v‖)
    (hG : MZRawDyson.GeneratedBy L U)
    (hA : (MZYosida.rawCompression K L).IsClosable)
    (S : ℝ→K→L[ℂ] K) (hS : MZRawDyson.SemigroupOnPositive S)
    (hsg : MZRawDyson.GeneratedBy (MZYosida.rawCompression K L).closure S)
    (hSC : ∀ t≥0,∀ x, ‖S t x‖≤‖x‖)
    (F : ∀ a : Friction, UnrestrictedH8Feedback K U a) :
    let B (a : Friction) := singularEmbedding (F a).S (F a).semigroup (F a).contract
    let C := singularEmbedding S hS hSC
    ∀ x, Tendsto (fun u : ℝ=> B (datumFriction u) x) atTop (𝓝 (C x)) := by
  intro B C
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
  let c := ‖(J K).toContinuousLinearMap.adjoint (L ⟨(y.1:H),y.2⟩)‖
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
  exact squeeze_zero (fun _=>norm_nonneg _) (fun u=>h8_unrestricted_feedback_resolvent_core
    L U K hU hc hG (datumFriction u) (F (datumFriction u)) y) hb

#print axioms h8_unrestricted_actual_strong_resolvent
end MZFeedbackUnrestricted
