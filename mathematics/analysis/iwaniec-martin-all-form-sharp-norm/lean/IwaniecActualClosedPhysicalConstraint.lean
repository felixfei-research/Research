import IwaniecActualWeakGaugeRadius
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Compactness.Compact

/-! Actual pointwise L²-radius constraint is weak-* compact via Riesz,
and the closed distributional graph has closed first projection.
The derivative pairing uses actual L² test vectors, not an assumed
closed constraint. This is the existence part of manuscript §2.
Input test pair values must be the intended periodic test value and
negative formal-adjoint derivative; their physical construction and
coclosed identification are separate. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000
variable {Q U E T : Type*} [MeasurableSpace Q]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (μ : Measure Q)

theorem pointRadius_zero (R : ℝ) (hR : 0≤R) : (0:H2 μ E)∈pointRadius μ R := by
  change ∀ᵐ q ∂μ,‖(0:H2 μ E) q‖≤R
  filter_upwards [Lp.coeFn_zero E 2 μ] with q he
  change (0:H2 μ E) q=0 at he
  rw [he,norm_zero]
  exact hR

private abbrev Zstar := WeakDual ℝ (H2 μ E)

private def dualRep (ell : Zstar (E:=E) μ) : H2 μ E :=
  (InnerProductSpace.toDual ℝ (H2 μ E)).symm (WeakDual.toStrongDual ell)

private theorem dualRep_eval (ell : Zstar (E:=E) μ) (v : H2 μ E) :
    ell v = ⟪dualRep μ ell,v⟫ := by
  symm
  exact InnerProductSpace.toDual_symm_apply

private def weakRadius (R : ℝ) : Set (Zstar (E:=E) μ) :=
  {ell | dualRep μ ell∈pointRadius μ R}

private def validHalf (R : ℝ) (p : (H2 μ E)×ℝ) : Prop :=
  ∀ z∈pointRadius μ R,⟪z,p.1⟫≤p.2

private theorem weakRadius_halfspaces (R : ℝ) (hR : 0≤R) :
    weakRadius (E:=E) μ R =
      ⋂ p : (H2 μ E)×ℝ, ⋂ (_ : validHalf μ R p), {ell : Zstar (E:=E) μ | ell p.1≤p.2} := by
  ext ell
  simp only [mem_iInter,mem_setOf_eq]
  constructor
  · intro hell p hp
    rw [dualRep_eval]
    exact hp _ hell
  · intro hall
    by_contra hbad
    let z := dualRep μ ell
    have hnon : (pointRadius (E:=E) μ R).Nonempty := ⟨0,pointRadius_zero μ R hR⟩
    obtain ⟨p,hp,hmin⟩ := exists_norm_eq_iInf_of_complete_convex hnon (pointRadius_closed μ R).isComplete
      (pointRadius_convex μ R) z
    let v := z-p
    have hvar : ∀ w∈pointRadius μ R,⟪z-p,w-p⟫≤0 :=
      (norm_eq_iInf_iff_real_inner_le_zero (u:=z) (v:=p) (pointRadius_convex (E:=E) μ R) hp).1 hmin
    have hb : validHalf μ R (v,⟪p,v⟫) := by
      intro w hw
      have hh := hvar w hw
      change ⟪v,w-p⟫≤0 at hh
      rw [real_inner_comm (w-p) v,inner_sub_left,sub_nonpos] at hh
      exact hh
    have hv : v≠0 := by
      intro hz
      exact hbad (show z∈pointRadius μ R from (sub_eq_zero.mp hz).symm ▸ hp)
    have hh := hall (v,⟪p,v⟫) hb
    rw [dualRep_eval] at hh
    have hpos : 0<⟪v,v⟫ := real_inner_self_pos.mpr hv
    change 0<⟪z-p,v⟫ at hpos
    rw [inner_sub_left] at hpos
    linarith

private theorem weakRadius_compact [IsProbabilityMeasure μ] (R : ℝ) (hR : 0≤R) :
    IsCompact (weakRadius (E:=E) μ R) := by
  apply (WeakDual.isCompact_closedBall ℝ (0 : StrongDual ℝ (H2 μ E)) R).of_isClosed_subset
  · rw [weakRadius_halfspaces μ R hR]
    exact isClosed_iInter (fun p=>isClosed_iInter (fun _=>isClosed_le (WeakDual.eval_continuous p.1) continuous_const))
  · intro ell he
    change dualRep μ ell∈pointRadius μ R at he
    have hn := pointRadius_norm_bound μ R hR _ he
    have hnorm : ‖dualRep μ ell‖=‖WeakDual.toStrongDual ell‖ :=
      (InnerProductSpace.toDual ℝ (H2 μ E)).symm.norm_map _
    change WeakDual.toStrongDual ell∈Metric.closedBall (0:StrongDual ℝ (H2 μ E)) R
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right,←hnorm]
    exact hn

def weakRadiusConstraint (W : T→H2 μ U) (V : T→H2 μ E) (a : H2 μ E) (R : ℝ) :
    Set (H2 μ U) :=
  {v | weakGaugePi μ W v=v ∧ ∃ z∈pointRadius μ R, ∀ φ,⟪V φ,z⟫=⟪V φ,a⟫+⟪W φ,v⟫}

private def weakGraph (W : T→H2 μ U) (V : T→H2 μ E) (a : H2 μ E) (R : ℝ) :
    Set ((H2 μ U)×(weakRadius (E:=E) μ R)) :=
  {p | weakGaugePi μ W p.1=p.1 ∧ ∀ φ,(p.2.val : Zstar (E:=E) μ) (V φ)=⟪V φ,a⟫+⟪W φ,p.1⟫}

private theorem weakGraph_closed (W : T→H2 μ U) (V : T→H2 μ E) (a : H2 μ E) (R : ℝ) :
    IsClosed (weakGraph μ W V a R) := by
  unfold weakGraph
  simp only [setOf_and,setOf_forall]
  apply IsClosed.inter
  · exact isClosed_eq ((weakGaugePi μ W).continuous.comp continuous_fst) continuous_fst
  · apply isClosed_iInter
    intro φ
    exact isClosed_eq ((WeakDual.eval_continuous (V φ)).comp (continuous_subtype_val.comp continuous_snd))
      (continuous_const.add ((innerSL ℝ (W φ)).continuous.comp continuous_fst))

private theorem weakGraph_projects_exactly (W : T→H2 μ U) (V : T→H2 μ E) (a : H2 μ E) (R : ℝ) :
    Prod.fst '' weakGraph μ W V a R = weakRadiusConstraint μ W V a R := by
  ext v
  unfold weakRadiusConstraint
  constructor
  · rintro ⟨⟨v',ell⟩,hg,rfl⟩
    obtain ⟨hf,hd⟩ := hg
    refine ⟨hf,dualRep μ ell.val,ell.property,?_⟩
    intro φ
    have h := hd φ
    change (ell.val : Zstar (E:=E) μ) (V φ)=⟪V φ,a⟫+⟪W φ,v'⟫ at h
    rw [dualRep_eval] at h
    exact (real_inner_comm (dualRep μ ell.val) (V φ)).trans h
  · rintro ⟨hf,z,hz,hd⟩
    let ell : Zstar (E:=E) μ := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (H2 μ E) z)
    have he : dualRep μ ell=z := by
      unfold dualRep ell WeakDual.toStrongDual
      rw [LinearEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]
    refine ⟨(v,⟨ell,show dualRep μ ell∈pointRadius μ R from he.symm ▸ hz⟩),⟨hf,?_⟩,rfl⟩
    intro φ
    change ell (V φ)=⟪V φ,a⟫+⟪W φ,v⟫
    calc ell (V φ) = ⟪dualRep μ ell,V φ⟫ := dualRep_eval μ ell (V φ)
         _ = ⟪V φ,z⟫ := by rw [he,real_inner_comm]
         _ = _ := hd φ

theorem literal_closed_weak_constraint [IsProbabilityMeasure μ] (W : T→H2 μ U)
    (V : T→H2 μ E) (a : H2 μ E) (R : ℝ) (hR : 0≤R) :
    IsClosed (weakRadiusConstraint μ W V a R) := by
  letI : CompactSpace (weakRadius (E:=E) μ R) := isCompact_iff_compactSpace.mp (weakRadius_compact μ R hR)
  rw [←weakGraph_projects_exactly]
  exact isClosedMap_fst_of_compactSpace _ (weakGraph_closed μ W V a R)

theorem literal_convex_weak_constraint (W : T→H2 μ U) (V : T→H2 μ E) (a : H2 μ E) (R : ℝ) :
    Convex ℝ (weakRadiusConstraint μ W V a R) := by
  rw [convex_iff_add_mem]
  rintro v ⟨hv,z,hz,hdv⟩ w ⟨hw,y,hy,hdw⟩ s t hs ht hst
  refine ⟨by rw [map_add,map_smul,map_smul,hv,hw],
    s • z+t • y,(convex_iff_add_mem.mp (pointRadius_convex μ R)) hz hy hs ht hst,?_⟩
  intro φ
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hdv,hdw,inner_add_right,
    real_inner_smul_right,real_inner_smul_right]
  nlinarith only [congrArg (fun c=>c*⟪V φ,a⟫) hst]

theorem literal_weak_constraint_minimizer [IsProbabilityMeasure μ]
    (W : T→H2 μ U) (V : T→H2 μ E) (a : H2 μ E) (R : ℝ)
    (hR : 0≤R) (ha : a∈pointRadius μ R) (η : H2 μ U) :
    ∃ ζ∈weakRadiusConstraint μ W V a R,
      (‖η-ζ‖=⨅ v : weakRadiusConstraint μ W V a R,‖η-(v:H2 μ U)‖) ∧
      ∀ v∈weakRadiusConstraint μ W V a R,⟪η-ζ,v-ζ⟫≤0 := by
  have h0 : (0:H2 μ U)∈weakRadiusConstraint μ W V a R := by
    refine ⟨map_zero _,a,ha,?_⟩
    intro φ; simp
  have hC := literal_convex_weak_constraint μ W V a R
  obtain ⟨ζ,hζ,hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0,h0⟩
    (literal_closed_weak_constraint μ W V a R hR).isComplete hC η
  exact ⟨ζ,hζ,hmin,(norm_eq_iInf_iff_real_inner_le_zero hC hζ).mp hmin⟩

#print axioms IwaniecMartin.literal_closed_weak_constraint
#print axioms IwaniecMartin.literal_convex_weak_constraint
#print axioms IwaniecMartin.literal_weak_constraint_minimizer
end IwaniecMartin
