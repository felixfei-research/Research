import RobinJointGraphLinear
import RobinPhysicalEigenMinmax
import RobinWeakFormsMatrices
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1600000
theorem moving_trial_lower (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    (hInside : ∀ C : Set (Point dim),IsCompact C→C⊆K.carrier→∀ᶠ n in atTop,C⊆(D n).carrier)
    {c : Point dim} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier) (hb₀ : ball c r⊆K.carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R) (hRadius₀ : ∀ z∈K.carrier,‖z-c‖≤R)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    {β : ℕ→ℝ} {b E : ℝ} (hβ : Tendsto β atTop (𝓝 b))
    {N : ℕ} (u : ∀ n,Fin N→H1 (D n)) (M : ℝ) (hM : ∀ n i,‖u n i‖≤M)
    (hO : ∀ n,Orthonormal ℝ (H1Mass (D n) ∘ u n))
    (hE : ∀ (n : ℕ) (a : Fin N→ℝ),robinActualQ (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion dim) (β n)
      (∑ i,a i•u n i)≤E*(∑ i,(a i)^2)) :
    RobinPhysicalTrial (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion dim) b E N := by
  obtain ⟨φ,hφ,v,hv,hw,hm⟩:=joint_variable_graph_compact A D K hDA hr hR hb hRadius hD u M hM
  let D' := D ∘ φ
  let u' : ∀ n,Fin N→H1 (D' n) := fun n=>u (φ n)
  have hDA' : ∀ n,(D' n).carrier⊆A.carrier := fun n=>hDA (φ n)
  have hD' : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D' n) z) atTop (𝓝 (ambientIndicator K z)) :=
    hD.mono fun z hz=>hz.comp hφ.tendsto_atTop
  have hInside' (C : Set (Point dim)) (hc : IsCompact C) (hCK : C⊆K.carrier) :
      ∀ᶠ n in atTop,C⊆(D' n).carrier := hφ.tendsto_atTop.eventually (hInside C hc hCK)
  have hV (i : Fin N) : ambientRestrictGraph K A hKA (v i)∈H1 K :=
    variable_graph_limit_H1 A D' K hDA' hKA hInside' (fun n=>u' n i) (v i) (hw i)
  let w (i : Fin N) : H1 K := ⟨ambientRestrictGraph K A hKA (v i),hV i⟩
  have hmass (i : Fin N) : ambientEmbed K A (H1Mass K (w i))=massMap A.carrier (v i) :=
    ambient_restrict_mass_exact A D' K hKA hD' (fun n=>u' n i) (v i) (hm i)
  refine ⟨w,?_,?_⟩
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
    have hEq := tendsto_nhds_unique H tendsto_const_nhds
    change ⟪H1Mass K (w i),H1Mass K (w j)⟫_ℝ=_
    rw [←ambient_embed_inner K A hKA,hmass,hmass]
    exact hEq
  · intro a
    let z (n : ℕ) := ∑ i,a i•u' n i
    let V := ∑ i,a i•v i
    have hW := joint_graph_weak_combination A D' u' v hw a
    have hMass := joint_graph_mass_combination A D' u' v hm a
    have hEq : ambientRestrictGraph K A hKA V=(∑ i,a i•w i).val :=
      joint_restrict_combination A K hKA v hV a
    have hMassEq := ambient_restrict_mass_exact A D' K hKA hD' z V hMass
    rw [hEq] at hMassEq
    have hmz : Tendsto (fun n=>ambientEmbed (D' n) A (massMap (D' n).carrier (z n).val)) atTop
        (𝓝 (ambientEmbed K A (massMap K.carrier (∑ i,a i•w i).val))) := by
      rw [hMassEq]
      exact hMass
    have hz (n : ℕ) : ‖z n‖≤∑ i,|a i| * M := by
      unfold z
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM (φ n) i) (abs_nonneg _)
    have hTrace := hausdorff_trace_norm_converges A D' K hDA' hKA hD' hr hR
      (fun n=>hb (φ n)) hb₀ (fun n=>hRadius (φ n)) hRadius₀ (h.comp hφ.tendsto_atTop) z
      (∑ i,a i•w i) hz hmz
    have hB := (hβ.comp hφ.tendsto_atTop).mul (hTrace.pow 2)
    have H := variable_energy_lower A D' K hDA' hKA z V hW hB
      (E:=E*(∑ i,(a i)^2)) (Eventually.of_forall (fun n=>hE (φ n) a))
    rw [hEq] at H
    exact H
#print axioms moving_trial_lower
end RobinFull
