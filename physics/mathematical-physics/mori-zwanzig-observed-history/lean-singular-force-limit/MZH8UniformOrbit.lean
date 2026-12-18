import MZH8StrongResolvent

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZResidue
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem h8_embedding_commutes
    (A : V→ₗ.[ℂ] V) (S : ℝ→V→L[ℂ] V) (hS : MZRawDyson.SemigroupOnPositive S)
    (hc : ∀ t≥0,∀ x, ‖S t x‖≤‖x‖) (hG : MZRawDyson.GeneratedBy A S)
    (t : ℝ) (ht : 0≤t) (x : V) :
    singularEmbedding S hS hc (S t x)=S t (singularEmbedding S hS hc x) := by
  let C := singularEmbedding S hS hc
  have hX : (C x,C x-x)∈A.graph := by
    apply (hG _ _).mpr
    simpa only [C,singularEmbedding,generatorLaplaceOne_apply,one_smul] using
      actual_laplace_generator_pair S hS.1 hc hS.2.2 hS.2.1 (1:ℂ) (by norm_num) x
  have hY := h8_generator_orbit_commutes A S hS hG hX t ht
  have h := actual_laplace_recovers_generator_pair S hS.1 hc hS.2.2 hS.2.1 1 (by norm_num)
    ((hG _ _).mp hY)
  rwa [one_smul,map_sub,sub_sub_cancel] at h

set_option maxHeartbeats 1500000 in
theorem h8_uniform_orbit_from_actual_resolvents
    (A : V→ₗ.[ℂ] V) (hA : A.IsClosed)
    (S : ℝ→V→L[ℂ] V) (hS : MZRawDyson.SemigroupOnPositive S)
    (hc : ∀ t≥0,∀ x, ‖S t x‖≤‖x‖) (hG : MZRawDyson.GeneratedBy A S)
    {α : Type*} {l : Filter α} (Q : α→ℝ→V→L[ℂ] V)
    (hQ : ∀ a, MZRawDyson.SemigroupOnPositive (Q a))
    (hqc : ∀ a t, 0≤t→∀ x, ‖Q a t x‖≤‖x‖)
    (hR : ∀ x, Tendsto (fun a=>singularEmbedding (Q a) (hQ a) (hqc a) x) l
      (𝓝 (singularEmbedding S hS hc x))) :
    ∀ (T : ℝ) (_ : 0<T) (x : V) (ε : ℝ), 0<ε →
      ∀ᶠ a in l, ∀ t∈Icc 0 T, ‖Q a t x-S t x‖<ε := by
  let C := singularEmbedding S hS hc
  let B := fun a=>singularEmbedding (Q a) (hQ a) (hqc a)
  have hD := singular_extrapolation_dense_embedding A S hS hc hG
  have hD₂ : DenseRange (C ∘ C) := hD.comp hD C.continuous
  have hcore (T : ℝ) (hT : 0<T) (y : V) (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ a in l, ∀ t∈Icc 0 T, ‖Q a t (C (C y))-S t (C (C y))‖<ε := by
    let x₁ := C y
    let x := C x₁
    let f₁ := feedbackOrbit S x₁
    let f₀ := feedbackOrbit S y
    let Δ := ε/(4*(1+T))
    have hΔ : 0<Δ := by dsimp [Δ]; positivity
    have hC₁ : Continuous f₁ := feedbackOrbit_continuous S hS.1 x₁
    have hC₀ : Continuous f₀ := feedbackOrbit_continuous S hS.1 y
    have hcompact₁ : IsCompact (f₁ '' Icc (0:ℝ) T) := isCompact_Icc.image hC₁
    have hcompact₀ : IsCompact (f₀ '' Icc (0:ℝ) T) := isCompact_Icc.image hC₀
    have hh (a) (z) : ‖B a z‖≤‖z‖ := h8_embedding_norm_le _ _ _ _
    have hcl (z) : ‖C z‖≤‖z‖ := h8_embedding_norm_le _ _ _ _
    have h1 := h8_uniform_contraction_on_compact hcompact₁ B C hh hcl hR Δ hΔ
    have h0 := h8_uniform_contraction_on_compact hcompact₀ B C hh hcl hR Δ hΔ
    have hX (v : V) : (C v,C v-v)∈A.graph := by
      apply (hG _ _).mpr
      simpa only [C,singularEmbedding,generatorLaplaceOne_apply,one_smul] using
        actual_laplace_generator_pair S hS.1 hc hS.2.2 hS.2.1 (1:ℂ) (by norm_num) v
    filter_upwards [h1,h0] with a h1a h0a t ht
    let z := fun s=>B a (f₁ s)
    let dz := fun s=>B a (f₁ s-f₀ s)
    let Az := fun s=>z s-f₁ s
    let Aₐ := (h8GeneratorRelation (B a)).toLinearPMap
    obtain ⟨hAa,hGen⟩ := h8GeneratedBy_actual_graph (Q a) (hQ a) (hqc a)
    have hzb : Continuous z := (B a).continuous.comp hC₁
    have hDz (s) (hs : s∈Ioo 0 t) : HasDerivAt z (dz s) s := by
      have h := h8_generator_orbit_deriv A hA S hS hG (hX y) s hs.1
      let p : V→L[ℝ] V := (B a).restrictScalars ℝ
      have h' := p.hasFDerivAt.comp_hasDerivAt s h
      change HasDerivAt z (B a (S s (C y-y))) s at h'
      rw [map_sub,← h8_orbit_unfold S x₁ s hs.1.le,← h8_orbit_unfold S y s hs.1.le] at h'
      exact h'
    have hAaz (s) (_ : s∈Ioo 0 t) : (z s,Az s)∈Aₐ.graph := by
      apply (hGen _ _).mpr
      simpa only [z,Az,B,singularEmbedding,generatorLaplaceOne_apply,one_smul] using
        actual_laplace_generator_pair (Q a) (hQ a).1 (hqc a) (hQ a).2.2 (hQ a).2.1 1 (by norm_num) (f₁ s)
    have hdif (s) (hs : s∈Ioo 0 t) : ‖dz s-Az s‖≤Δ := by
      have hSx : f₁ s=C (f₀ s) := by
        unfold f₁ f₀
        rw [h8_orbit_unfold S x₁ s hs.1.le,h8_orbit_unfold S y s hs.1.le]
        exact (h8_embedding_commutes A S hS hc hG s hs.1.le y).symm
      have he : dz s-Az s=-(B a (f₀ s)-C (f₀ s)) := by
        dsimp only [dz,Az,z]
        rw [map_sub,← hSx]
        abel
      rw [he,norm_neg]
      exact (h0a _ ⟨s,⟨hs.1.le,hs.2.le.trans ht.2⟩,rfl⟩).le
    have hV := h8_path_variation Aₐ hAa (Q a) (hQ a) (hqc a) hGen z dz Az hzb t ht.1 hDz hAaz Δ hdif
    have hz0 : z 0=B a x₁ := by simp [z,f₁,feedbackOrbit,hS.2.1]
    have hI : ‖z 0-x‖<Δ := by
      rw [hz0]
      have hh := h1a (f₁ 0) ⟨0,⟨le_rfl,hT.le⟩,rfl⟩
      simpa [f₁,feedbackOrbit,hS.2.1,x] using hh
    have hZ : ‖z t-S t x‖<Δ := by
      have hQt := h1a (f₁ t) ⟨t,ht,rfl⟩
      have he : C (f₁ t)=S t x := by
        rw [show f₁ t=S t x₁ from h8_orbit_unfold S x₁ t ht.1]
        exact h8_embedding_commutes A S hS hc hG t ht.1 x₁
      simpa only [z,he] using hQt
    have hQZ : ‖Q a t x-Q a t (z 0)‖<Δ := by
      rw [← map_sub]
      exact (hqc a t ht.1 _).trans_lt (by rwa [norm_sub_rev] )
    have hV' : ‖Q a t (z 0)-z t‖≤Δ*t := by rwa [norm_sub_rev] at hV
    have htr := (norm_add_le (Q a t x-Q a t (z 0)+(Q a t (z 0)-z t)) (z t-S t x)).trans
      (add_le_add_right (norm_add_le _ _) _)
    rw [show Q a t x-Q a t (z 0)+(Q a t (z 0)-z t)+(z t-S t x)=Q a t x-S t x by abel] at htr
    have hh : Δ*(2+T) < ε := by
      dsimp [Δ]
      have hp : 0<4*(1+T) := by positivity
      have heq : ε/(4*(1+T))*(2+T)=ε*(2+T)/(4*(1+T)) := by ring
      rw [heq,div_lt_iff₀ hp]
      nlinarith
    have hTT := mul_le_mul_of_nonneg_left ht.2 hΔ.le
    change ‖Q a t x-S t x‖<ε
    nlinarith
  intro T hT x ε hε
  obtain ⟨y,⟨g,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp (hD₂ x) (ε/4) (by positivity)
  filter_upwards [hcore T hT g (ε/4) (by positivity)] with a ha t ht
  have hd₁ : ‖Q a t x-Q a t (C (C g))‖≤‖x-C (C g)‖ := by rw [←map_sub]; exact hqc a t ht.1 _
  have hd₂ : ‖S t (C (C g))-S t x‖≤‖x-C (C g)‖ := by rw [←map_sub,norm_sub_rev]; exact hc t ht.1 _
  have htr := (norm_add_le (Q a t x-Q a t (C (C g))+(Q a t (C (C g))-S t (C (C g))))
    (S t (C (C g))-S t x)).trans (add_le_add_right (norm_add_le _ _) _)
  rw [show Q a t x-Q a t (C (C g))+(Q a t (C (C g))-S t (C (C g)))+
      (S t (C (C g))-S t x)=Q a t x-S t x by abel] at htr
  have hh := ha t ht
  rw [dist_eq_norm] at hy
  change ‖x-C (C g)‖<ε/4 at hy

  linarith

#print axioms h8_uniform_orbit_from_actual_resolvents
end MZResidue
