import MakResolventEnergy
open scoped ENNReal InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {U V E : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq E]

noncomputable def restrictL2 (e : U ↪ V) (u : L2 V) : L2 U :=
  ⟨u ∘ e, ℓ2_mk_sq _ ((ℓ2_summable_sq u).comp_injective e.injective)⟩

noncomputable def extendL2 (e : U ↪ V) (u : L2 U) : L2 V := by
  classical
  refine ⟨Function.extend e u 0, ℓ2_mk_sq _ ?_⟩
  have hE : (fun j => (Function.extend e (⇑u) 0 j)^2) =
      Function.extend e (fun i => (u i)^2) 0 := by
    funext j
    by_cases hj : j∈Set.range e
    · obtain ⟨i,rfl⟩ := hj
      simp [e.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ hj,Function.extend_apply' _ _ _ hj]
      norm_num
  rw [hE]
  exact (summable_extend_zero e.injective).mpr (ℓ2_summable_sq u)

theorem extendL2_apply (e : U ↪ V) (u : L2 U) (i : U) : extendL2 e u (e i)=u i := by
  classical
  change Function.extend e (⇑u) 0 (e i) = u i
  exact e.injective.extend_apply _ _ _

theorem extendL2_zeroOutside (e : U ↪ V) (u : L2 U) {v : V} (hv : v∉Set.range e) :
    extendL2 e u v=0 := by
  classical
  change Function.extend e (⇑u) 0 v = 0
  exact Function.extend_apply' _ _ _ hv

theorem extend_inner (e : U ↪ V) (u : L2 U) (v : L2 V) :
    ⟪extendL2 e u,v⟫_ℝ=⟪u,restrictL2 e v⟫_ℝ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply HasSum.tsum_eq
  apply (e.injective.hasSum_iff (fun y hy => ?_)).mp
  · have hE : (fun x : U => ⟪extendL2 e u (e x), v (e x)⟫_ℝ) =
      (fun x : U => ⟪u x, restrictL2 e v x⟫_ℝ) := by
      funext x
      rw [extendL2_apply]
      rfl
    simpa only [Function.comp_def,hE] using lp.hasSum_inner u (restrictL2 e v)
  · rw [extendL2_zeroOutside e u hy,inner_zero_left]

noncomputable def liftNetwork (e : U ↪ V) (N : Network U E) : Network V E :=
  { head := e ∘ N.head
    tail := e ∘ N.tail
    conductance := N.conductance
    positive := N.positive
    incidentSummable := fun v => by
      by_cases h : v∈Set.range e
      · obtain ⟨x,rfl⟩ := h
        simpa [Function.comp_def,e.injective.eq_iff] using N.incidentSummable x
      · have hz (j : E) : ¬ (e (N.head j)=v ∨ e (N.tail j)=v) := by
          rintro (h₁|h₂) <;> exact h ⟨_,by assumption⟩
        simpa [Function.comp_def,hz] using (summable_zero : Summable (fun _ : E => (0:ℝ))) }

theorem vertex_weak_unique (N : Network V E) {ε : ℝ} (hε : 0<ε)
    (x : L2 V) (u : L2 V) (w : L2 E) (hw : (u,w)∈graph N)
    (hU : ∀ z : L2 V×L2 E, z∈graph N →
      ε*⟪u,z.1⟫_ℝ+⟪w,z.2⟫_ℝ=⟪x,z.1⟫_ℝ) :
    u=vertexResolvent N ε x := by
  let u' := vertexResolvent N ε x
  let w' := (vertexLifted N ε x).snd
  have hw' : (u',w')∈graph N := vertex_resolvent_in_graph N ε x
  have hz : (u-u',w-w')∈graph N := (graph N).sub_mem hw hw'
  have h1 := hU _ hz
  have h2 := vertex_resolvent_weak N hε x _ hz
  change ε*⟪u,u-u'⟫_ℝ+⟪w,w-w'⟫_ℝ=⟪x,u-u'⟫_ℝ at h1
  change ε*⟪u',u-u'⟫_ℝ+⟪w',w-w'⟫_ℝ=⟪x,u-u'⟫_ℝ at h2
  have h0 : ε*‖u-u'‖^2+‖w-w'‖^2=0 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left]
    linarith
  have hu : ‖u-u'‖=0 := by
    by_contra hn
    have hp : 0<‖u-u'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    have hp' : 0 < ε*‖u-u'‖^2 := mul_pos hε (pow_pos hp _)
    linarith [sq_nonneg ‖w-w'‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hu)

theorem vertex_resolvent_embed (e : U ↪ V) (N : Network U E) {ε : ℝ} (hε : 0<ε) (x : L2 U) :
    vertexResolvent (liftNetwork e N) ε (extendL2 e x) =
      extendL2 e (vertexResolvent N ε x) := by
  let u := vertexResolvent N ε x
  let w := (vertexLifted N ε x).snd
  have h0 : (u,w)∈graph N := vertex_resolvent_in_graph N ε x
  symm
  apply vertex_weak_unique (liftNetwork e N) hε (extendL2 e x) _ w
  · intro j
    have h := h0 j
    change w j = edgeGrad N u j at h
    rw [h]
    simp [edgeGrad,liftNetwork,extendL2_apply,u]
  · intro z hz
    have hz' : (restrictL2 e z.1,z.2)∈graph N := fun i => hz i
    rw [extend_inner,extend_inner]
    exact vertex_resolvent_weak N hε x _ hz'

theorem extend_delta (e : U ↪ V) (i : U) :
    extendL2 e (vertexDelta i) = vertexDelta (e i) := by
  classical
  ext j
  by_cases h : j∈Set.range e
  · obtain ⟨k,rfl⟩ := h
    change extendL2 e (vertexDelta i) (e k) = vertexDelta (e i) (e k)
    rw [extendL2_apply]
    simp [vertexDelta,lp.single_apply,Pi.single_apply,e.injective.eq_iff]
  · change extendL2 e (vertexDelta i) j = vertexDelta (e i) j
    rw [extendL2_zeroOutside e _ h]
    have hh : j ≠ e i := fun h' => h ⟨i,h'.symm⟩
    simp [vertexDelta,lp.single_apply,Pi.single_apply,hh,Ne.symm hh]

theorem root_mass_embed (e : U ↪ V) (N : Network U E) {ε : ℝ} (hε : 0<ε) (i : U) :
    ⟪vertexDelta (e i),vertexResolvent (liftNetwork e N) ε (vertexDelta (e i))⟫_ℝ =
      ⟪vertexDelta i,vertexResolvent N ε (vertexDelta i)⟫_ℝ := by
  rw [← extend_delta e i, vertex_resolvent_embed e N hε, extend_delta e i,
    edge_basis_pairing,edge_basis_pairing,extendL2_apply]

end MakWindow
