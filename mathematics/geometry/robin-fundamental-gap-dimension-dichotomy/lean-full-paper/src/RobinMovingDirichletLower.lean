import RobinJointGraphLinear
import RobinDirichletPhysicalTrial
import RobinPhysicalEigenMinmax
import RobinWeakFormsMatrices
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1600000
theorem moving_dirichlet_trial_lower (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    (hInside : ∀ C : Set (Point dim),IsCompact C→C⊆K.carrier→∀ᶠ n in atTop,C⊆(D n).carrier)
    {c : Point dim} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier) (hb₀ : ball c r⊆K.carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R) (hRadius₀ : ∀ z∈K.carrier,‖z-c‖≤R)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    {β : ℕ→ℝ} {E : ℝ} (hβ : Tendsto β atTop atTop) (hβ0 : ∀ n,0≤β n)
    {N : ℕ} (u : ∀ n,Fin N→H1 (D n)) (M : ℝ) (hM : ∀ n i,‖u n i‖≤M)
    (hO : ∀ n,Orthonormal ℝ (H1Mass (D n) ∘ u n))
    (hE : ∀ (n : ℕ) (a : Fin N→ℝ),robinActualQ (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion dim) (β n)
      (∑ i,a i•u n i)≤E*(∑ i,(a i)^2)) :
    RobinDirichletTrial (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion dim) E N := by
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
  refine ⟨w,?_,?_,?_⟩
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
  · intro i
    have hz (n : ℕ) : ‖u' n i‖≤M:=hM (φ n) i
    have hmz : Tendsto (fun n=>ambientEmbed (D' n) A (massMap (D' n).carrier (u' n i).val)) atTop
        (𝓝 (ambientEmbed K A (massMap K.carrier (w i).val))) := by
      rw [show ambientEmbed K A (massMap K.carrier (w i).val)=massMap A.carrier (v i) from hmass i]
      exact hm i
    have hTrace := hausdorff_trace_norm_converges A D' K hDA' hKA hD' hr hR
      (fun n=>hb (φ n)) hb₀ (fun n=>hRadius (φ n)) hRadius₀ (h.comp hφ.tendsto_atTop) (fun n=>u' n i)
      (w i) hz hmz
    let C₀ : CenteredRegion dim:=⟨K,c,hb₀ (mem_ball_self hr)⟩
    let X:=‖H1Trace C₀ (w i)‖
    have hBound n : β (φ n)*‖H1Trace (⟨D' n,c,hb (φ n) (mem_ball_self hr)⟩ : CenteredRegion dim) (u' n i)‖^2≤E := by
      classical
      have H:=hE (φ n) (fun j=>if j=i then 1 else 0)
      have he : (∑ j : Fin N,(if j=i then (1:ℝ) else 0)•u (φ n) j)=u (φ n) i := by simp
      rw [he] at H
      have he' : (∑ j : Fin N,(if j=i then (1:ℝ) else 0)^2)=1:=by simp
      rw [he',mul_one] at H
      unfold robinActualQ at H
      exact (le_add_of_nonneg_left (Finset.sum_nonneg (fun j:Fin dim=>fun _=>sq_nonneg ‖partialMap (D' n).carrier j (u' n i).val‖))).trans H
    by_contra hn
    have hX : 0<X:=norm_pos_iff.mpr hn
    have hL : ∀ᶠ n in atTop,X/2<‖H1Trace (⟨D' n,c,hb (φ n) (mem_ball_self hr)⟩ : CenteredRegion dim) (u' n i)‖ :=
      hTrace.eventually (eventually_gt_nhds (by change X/2<X; linarith))
    have hβ' := hβ.comp hφ.tendsto_atTop
    have hP : ∀ᶠ n in atTop, (|E|+1)/(X/2)^2≤β (φ n) :=
      tendsto_atTop.1 hβ' _
    obtain ⟨n,hn1,hn2⟩:=(hL.and hP).exists
    have hZ := pow_le_pow_left₀ (by positivity : 0≤X/2) hn1.le 2
    have hM0:=mul_le_mul_of_nonneg_left hZ (hβ0 (φ n))
    have hbnd:=mul_le_mul_of_nonneg_right hn2 (sq_nonneg (X/2))
    rw [div_mul_cancel₀ _ (sq_pos_of_pos (by positivity : 0<X/2)).ne'] at hbnd
    linarith only [hBound n,hM0,hbnd,le_abs_self E]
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
    have hB : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0):=tendsto_const_nhds
    have hQ' : ∀ n,(∑ i : Fin dim,‖partialMap (D' n).carrier i (z n).val‖^2)+0≤E*(∑ i,(a i)^2) := by
      intro n
      have H:=hE (φ n) a
      unfold robinActualQ at H
      rw [add_zero]
      exact (le_add_of_nonneg_right (mul_nonneg (hβ0 (φ n)) (sq_nonneg _))).trans H
    have H := variable_energy_lower A D' K hDA' hKA z V hW hB
      (E:=E*(∑ i,(a i)^2)) (Eventually.of_forall hQ')
    rw [hEq] at H
    simpa [robinActualQ] using H
#print axioms moving_dirichlet_trial_lower
end RobinFull
