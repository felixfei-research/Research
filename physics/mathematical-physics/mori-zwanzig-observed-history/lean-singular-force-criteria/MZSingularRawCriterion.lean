import MZSingularRaw

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZResidue
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (K : Submodule ℂ H) [K.HasOrthogonalProjection] [CompleteSpace K]

def singularOrbit (S : ℝ→K→L[ℂ] K) (g : K) (t : ℝ) : K := S (max t 0) g

theorem singularOrbit_continuous (S : ℝ→K→L[ℂ] K) (hS : MZRawDyson.SemigroupOnPositive S) (g : K) :
    Continuous (singularOrbit K S g) :=
  (hS.1 g).comp_continuous (continuous_id.max continuous_const) (fun t=>le_max_right t 0)

theorem singularOrbit_graph (A : K →ₗ.[ℂ] K) (S : ℝ→K→L[ℂ] K)
    (hS : MZRawDyson.SemigroupOnPositive S) (hg : MZRawDyson.GeneratedBy A S)
    (g : K) (t : ℝ) (ht : 0≤t) :
    (primitive (singularOrbit K S g) t,singularOrbit K S g t-g)∈A.graph := by
  have h := MZRawDyson.ambient_primitive_graph A S hS hg g ht
  have he : primitive (singularOrbit K S g) t=MZRawDyson.primitiveU S t g := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    simp [singularOrbit,max_eq_left hs.1]
  rw [he]
  simpa [singularOrbit,max_eq_left ht] using h

set_option maxHeartbeats 1200000 in
theorem singular_raw_matches_minimal_orbit
    (L : H →ₗ.[ℂ] H) (U : ℝ→H→L[ℂ] H)
    (hc : ∀ t≥0,∀ v, ‖U t v‖≤‖v‖)
    (h0 : ∀ v,U 0 v=v) (hg : MZRawDyson.GeneratedBy L U)
    (hA : (MZYosida.rawCompression K L).IsClosable)
    (S : ℝ→K→L[ℂ] K) (hS : MZRawDyson.SemigroupOnPositive S)
    (hsg : MZRawDyson.GeneratedBy (MZYosida.rawCompression K L).closure S)
    (T : ℝ) (hT : 0<T) (g : K) (M : MZRaw.RawMotion K L.graph T (g:H)) :
    ∀ t∈Icc 0 T, M.w t=(singularOrbit K S g t:H) := by
  let A := MZYosida.rawCompression K L
  let v := fun t => K.orthogonalProjection (M.w t)
  let u := singularOrbit K S g
  have hv : Continuous v := K.orthogonalProjection.continuous.comp M.continuous_w
  have hu := singularOrbit_continuous K S hS g
  have hV (t) (ht : t∈Icc 0 T) : (v t:H)=M.w t :=
    K.starProjection_eq_self_iff.mpr (M.inK t ht)
  have hVprim (t) (ht : t∈Icc 0 T) : ((primitive v t:K):H)=primitive M.w t := by
    rw [show ((primitive v t:K):H)=primitive (fun s=>(v s:H)) t from
      (feedback_primitive_CLM K.subtypeL v hv.locallyIntegrable t).symm]
    unfold primitive
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact hV s ⟨hs.1,hs.2.trans ht.2⟩
  have huv (t) (ht : t∈Icc 0 T) : (primitive v t,v t-g)∈A.closure.graph := by
    rw [← hA.graph_closure_eq_closure_graph]
    apply (Submodule.le_topologicalClosure _)
    apply (singular_rawCompression_graph K L _ _).mpr
    refine ⟨M.u t,?_,?_⟩
    · rw [hVprim t ht]
      exact M.rawGraph t ht
    · change _ = (v t:H)-(g:H)
      rw [hV t ht,M.equation t ht]
      abel
  have huU (t) (ht : t∈Icc 0 T) : (primitive u t,u t-g)∈A.closure.graph :=
    singularOrbit_graph K A.closure S hS hsg g t ht.1
  have he := singular_integrated_unique A.closure.graph
    (singular_minimum_graph_dissipative K L U hc h0 hg hA) T hT g v u hv hu huv huU
  intro t ht
  rw [← hV t ht,he t ht]

set_option maxHeartbeats 1400000 in
theorem singular_raw_iff_force_in_original_space
    (L : H →ₗ.[ℂ] H) (U : ℝ→H→L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ v, ‖U t v‖≤‖v‖) (hg : MZRawDyson.GeneratedBy L U)
    (hA : (MZYosida.rawCompression K L).IsClosable)
    (S : ℝ→K→L[ℂ] K) (hS : MZRawDyson.SemigroupOnPositive S)
    (hsg : MZRawDyson.GeneratedBy (MZYosida.rawCompression K L).closure S)
    (T : ℝ) (hT : 0<T) (g : K) :
    let B := generatorLaplaceOne U hU.1 hc hU.2.2 hU.2.1
    let w := fun t=>(singularOrbit K S g t:H)
    Nonempty (MZRaw.RawMotion K L.graph T (g:H)) ↔
      ∀ t∈Icc 0 T, singularForceCoordinate B w g t ∈ range B := by
  intro B w
  let A := MZYosida.rawCompression K L
  let u := singularOrbit K S g
  have hu := singularOrbit_continuous K S hS g
  have hw : Continuous w := K.subtypeL.continuous.comp hu
  have hud (t : ℝ) : ((primitive u t:K):H)=primitive w t :=
    (feedback_primitive_CLM K.subtypeL u hu.locallyIntegrable t).symm
  have hUF (t : ℝ) (ht : 0≤t) : (primitive u t,u t-g)∈A.closure.graph :=
    singularOrbit_graph K A.closure S hS hsg g t ht
  constructor
  · rintro ⟨M⟩ t ht
    have he := singular_raw_matches_minimal_orbit K L U hc hU.2.1 hg hA S hS hsg T hT g M
    have hJ : primitive M.w t=primitive w t := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact he s ⟨hs.1,hs.2.trans ht.2⟩
    have hmem : (primitive w t,M.u t)∈L.graph := hJ ▸ M.rawGraph t ht
    refine ⟨M.u t-(w t-(g:H)),?_⟩
    apply (singularForceCoordinate_recovery L U hU.1 hc hU.2.2 hU.2.1 hg w g t _).mpr
    convert hmem using 2
    abel
  · intro hF
    have hx (t) (ht : t∈Icc 0 T) : ∃ y, (primitive w t,y)∈L.graph ∧
        K.starProjection y = w t-(g:H) := by
      obtain ⟨f,hf⟩ := hF t ht
      let y := w t-(g:H)+f
      have hY : (primitive w t,y)∈L.graph :=
        (singularForceCoordinate_recovery L U hU.1 hc hU.2.2 hU.2.1 hg w g t f).mp hf
      have hV : ((primitive u t:K):H) = primitive w t := hud t
      let yK := K.orthogonalProjection y
      have hO : (primitive u t,yK)∈A.graph :=
        (singular_rawCompression_graph K L _ _).mpr ⟨y,hV.symm ▸ hY,rfl⟩
      have hOC : (primitive u t,yK)∈A.closure.graph := by
        rw [← hA.graph_closure_eq_closure_graph]
        exact (Submodule.le_topologicalClosure _) hO
      have hE := MZRawDyson.graph_is_functional A.closure hOC (hUF t ht.1)
      exact ⟨y,hY,congrArg (fun x : K=>(x:H)) hE⟩
    let y (t : ℝ) := if ht : t∈Icc 0 T then (hx t ht).choose else 0
    have hyG (t) (ht : t∈Icc 0 T) : (primitive w t,y t)∈L.graph := by
      simpa only [y,dif_pos ht] using (hx t ht).choose_spec.1
    have hyQ (t) (ht : t∈Icc 0 T) : K.starProjection (y t)=w t-(g:H) := by
      simpa only [y,dif_pos ht] using (hx t ht).choose_spec.2
    refine ⟨⟨w,y,hw,(fun t _=>(u t).2),?_,hyG,?_⟩⟩
    · intro t _
      change primitive w t∈K
      rw [← hud t]
      exact (primitive u t).2
    · intro t ht
      rw [hyQ t ht]
      abel

#print axioms singular_raw_iff_force_in_original_space
end MZResidue
