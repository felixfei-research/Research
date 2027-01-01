import RobinWeakFormsMatrices
import RobinJointVariableGraph
import RobinVariableEnergyLower
import RobinHausdorffIndicator
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1000000
theorem ambient_weak_partial_zero (A : Region 2) (D : ℕ→Region 2)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (u : ∀ n,H1 (D n)) (v : BulkGraph A.carrier) (i : Fin 2)
    (hw : ∀ L : BulkGraph A.carrier→L[ℝ]ℝ,Tendsto (fun n=>L (ambientGraph (D n) A (u n))) atTop (𝓝 (L v)))
    (h0 : Tendsto (fun n=>‖partialMap (D n).carrier i (u n).val‖) atTop (𝓝 0)) :
    partialMap A.carrier i v=0 := by
  let V:=partialMap A.carrier i v
  let L:BulkGraph A.carrier→L[ℝ]ℝ:=(innerSL ℝ V).comp (partialMap A.carrier i)
  have H:=hw L
  have hNorm : Tendsto (fun n=>‖partialMap A.carrier i (ambientGraph (D n) A (u n))‖) atTop (𝓝 0) := by
    simp_rw [ambient_graph_partial,ambient_embed_norm _ _ (hDA _)]
    exact h0
  have hInner : Tendsto (fun n=>L (ambientGraph (D n) A (u n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _=>norm_nonneg _) _ (by simpa using hNorm.const_mul ‖V‖)
    intro n
    change |⟪V,partialMap A.carrier i (ambientGraph (D n) A (u n))⟫_ℝ|≤_
    exact abs_real_inner_le_norm _ _
  have he:=tendsto_nhds_unique H hInner
  change ⟪V,V⟫_ℝ=0 at he
  rw [real_inner_self_eq_norm_sq] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)
theorem thin_solid_limit_joint_compact (A : Region 2) (D : ℕ→Region 2) (K : Region 2)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    {c : Point 2} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier) (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    (u : ∀ n,Fin 2→H1 (D n)) (M : ℝ) (hM : ∀ n i,‖u n i‖≤M)
    (hO : ∀ n,Orthonormal ℝ (H1Mass (D n)∘u n))
    (hV0 : ∀ i,Tendsto (fun n=>‖partialMap (D n).carrier 1 (u n i).val‖) atTop (𝓝 0)) :
    ∃ (φ : ℕ→ℕ) (w : Fin 2→H1 K) (v : Fin 2→BulkGraph A.carrier),StrictMono φ ∧
      Orthonormal ℝ (H1Mass K∘w) ∧
      (∀ i,partialMap K.carrier 1 (w i).val=0) ∧
      (∀ i,ambientRestrictGraph K A hKA (v i)=(w i).val) ∧
      (∀ i (L : BulkGraph A.carrier→L[ℝ]ℝ),Tendsto (fun n=>L (ambientGraph (D (φ n)) A (u (φ n) i))) atTop (𝓝 (L (v i)))) ∧
      ∀ i,Tendsto (fun n=>massMap A.carrier (ambientGraph (D (φ n)) A (u (φ n) i))) atTop
        (𝓝 (ambientEmbed K A (H1Mass K (w i)))) := by
  have hD:=region_hausdorff_indicator A D K h
  obtain ⟨φ,hφ,v,hv,hw,hm⟩:=joint_variable_graph_compact A D K hDA hr hR hb hRadius hD u M hM
  let D' := D∘φ
  let u' : ∀ n,Fin 2→H1 (D' n):=fun n=>u (φ n)
  have hDA' (n : ℕ) : (D' n).carrier⊆A.carrier:=hDA (φ n)
  have hD': ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D' n) z) atTop (𝓝 (ambientIndicator K z)) :=
    hD.mono fun z hz=>hz.comp hφ.tendsto_atTop
  have hInside' (C : Set (Point 2)) (hc : IsCompact C) (hCK : C⊆K.carrier) :
      ∀ᶠ n in atTop,C⊆(D' n).carrier := hφ.tendsto_atTop.eventually (region_hausdorff_compact_inside D K h C hc hCK)
  have hV (i : Fin 2) : ambientRestrictGraph K A hKA (v i)∈H1 K :=
    variable_graph_limit_H1 A D' K hDA' hKA hInside' (fun n=>u' n i) (v i) (hw i)
  let w (i : Fin 2) : H1 K:=⟨ambientRestrictGraph K A hKA (v i),hV i⟩
  have hmass (i : Fin 2) : ambientEmbed K A (H1Mass K (w i))=massMap A.carrier (v i) :=
    ambient_restrict_mass_exact A D' K hKA hD' (fun n=>u' n i) (v i) (hm i)
  refine ⟨φ,w,v,hφ,?_,?_,fun i=>rfl,hw,?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    have H := (hm i).inner (𝕜:=ℝ) (hm j)
    have he (n : ℕ) : ⟪massMap A.carrier (ambientGraph (D' n) A (u' n i)),
        massMap A.carrier (ambientGraph (D' n) A (u' n j))⟫_ℝ=if i=j then 1 else 0 := by
      rw [ambient_graph_mass,ambient_graph_mass,ambient_embed_inner _ _ (hDA' n)]
      exact orthonormal_iff_ite.mp (hO (φ n)) i j
    have He : (fun n=>⟪massMap A.carrier (ambientGraph (D (φ n)) A (u (φ n) i)),
      massMap A.carrier (ambientGraph (D (φ n)) A (u (φ n) j))⟫_ℝ)=fun _ : ℕ=>if i=j then 1 else 0 := funext he
    rw [He] at H
    have he':=tendsto_nhds_unique H tendsto_const_nhds
    change ⟪H1Mass K (w i),H1Mass K (w j)⟫_ℝ=_
    rw [←ambient_embed_inner K A hKA,hmass,hmass]
    exact he'
  · intro i
    have H:=ambient_weak_partial_zero A D' hDA' (fun n=>u' n i) (v i) 1 (hw i) ((hV0 i).comp hφ.tendsto_atTop)
    change partialMap K.carrier 1 (ambientRestrictGraph K A hKA (v i))=0
    rw [ambient_restrict_graph_partial,H,map_zero]
  · intro i
    rw [hmass]
    exact hm i
#print axioms ambient_weak_partial_zero
#print axioms thin_solid_limit_joint_compact
end RobinFull
