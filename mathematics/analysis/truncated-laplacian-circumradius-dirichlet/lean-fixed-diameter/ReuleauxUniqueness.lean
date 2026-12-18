import ReuleauxWidth
namespace TruncatedCircumradius
open Set Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

theorem constantWidth_eq_of_subset {K L : Set V} {D : ℝ}
    (hK : IsClosed K) (hc : Convex ℝ K) (hsub : K ⊆ L)
    (hk : ConstantWidth K D) (hl : ConstantWidth L D) : K=L := by
  apply Subset.antisymm hsub
  intro z hz
  by_contra H
  obtain ⟨F,s,hsK,hs⟩ := geometric_hahn_banach_closed_point hc hK H
  let v := (InnerProductSpace.toDual ℝ V).symm F
  have hf (x : V) : @inner ℝ V _ v x = F x := InnerProductSpace.toDual_symm_apply
  have hnv : v ≠ 0 := by
    intro hv
    obtain ⟨u,hu⟩ := (NormedSpace.sphere_nonempty.mpr zero_le_one :
      (sphere (0:V) 1).Nonempty)
    have hu' : ‖u‖=1 := by simpa [mem_sphere,dist_zero_right] using hu
    obtain ⟨x,hx,_,_,_⟩ := (hk u hu').2
    have hf0 (y : V) : F y = 0 := by rw [← hf,hv,inner_zero_left]
    have H' := hsK x hx
    rw [hf0] at H' hs
    linarith
  let r := ‖v‖
  have hr : 0<r := norm_pos_iff.mpr hnv
  let u := r⁻¹ • v
  have hu : ‖u‖=1 := by
    rw [show u=r⁻¹ • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  obtain ⟨x,hx,y,hy,Hxy⟩ := (hk u hu).2
  have Hzx : 0 < @inner ℝ V _ u (z-x) := by
    change 0 < @inner ℝ V _ (r⁻¹ • v) (z-x)
    rw [real_inner_smul_left,hf,map_sub]
    exact mul_pos (inv_pos.mpr hr) (sub_pos.mpr ((hsK x hx).trans hs))
  have HH := (hl u hu).1 z hz y (hsub hy)
  rw [show z-y=(z-x)+(x-y) by abel,inner_add_right,Hxy] at HH
  linarith

theorem constantWidth_closure {K : Set V} {D : ℝ} (hw : ConstantWidth K D) :
    ConstantWidth (closure K) D := by
  intro u hu
  have H := hw u hu
  refine ⟨?_,?_⟩
  · intro x hx y hy
    have hclosed : IsClosed {p : V×V | @inner ℝ V _ u (p.1-p.2) ≤ D} :=
      isClosed_le ((axis u).continuous.comp (continuous_fst.sub continuous_snd)) continuous_const
    have hsets : K ×ˢ K ⊆ {p : V×V | @inner ℝ V _ u (p.1-p.2) ≤ D} :=
      fun p hp => H.1 p.1 hp.1 p.2 hp.2
    have hmem : (x,y) ∈ closure (K ×ˢ K) := by
      rw [closure_prod_eq]
      exact ⟨hx,hy⟩
    exact closure_minimal hsets hclosed hmem
  · obtain ⟨x,hx,y,hy,h⟩ := H.2
    exact ⟨x,subset_closure hx,y,subset_closure hy,h⟩

theorem planar_constantWidth_minimizer_is_reuleaux
    (h₂ : Module.finrank ℝ V = 2) {Ω : Set V} (ho : IsOpen Ω)
    (hc : Convex ℝ Ω) (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω)
    {D : ℝ} (hD : 0<D) (hw : ConstantWidth (closure Ω) D)
    (hmin : spectralPrincipal Ω = diameterEigenMinimum V D) :
    ∃ a b c : V, ‖b-a‖=D ∧ ‖c-a‖=D ∧ ‖b-c‖=D ∧ closure Ω=threeDisks a b c D := by
  have hd : Metric.diam Ω = D := by
    rw [← Metric.diam_closure]
    exact constantWidth_diam hD hw inferInstance
  obtain ⟨z,_,hz,hpair⟩ := (diameter_lower_and_equality ho hc hne hb hD hd).2.1 hmin
  let z' : Fin 3 → V := z ∘ (finCongr (by omega)).symm
  have hmem (i : Fin 3) : z' i ∈ closure Ω := hz _
  have hpair' (i j : Fin 3) (h : i≠j) : ‖z' i-z' j‖=D := by
    rw [← dist_eq_norm]
    exact hpair _ _ (fun H => h ((finCongr (by omega)).symm.injective H))
  let a := z' 0
  let b := z' 1
  let c := z' 2
  have hab : ‖b-a‖=D := hpair' 1 0 (by decide)
  have hac : ‖c-a‖=D := hpair' 2 0 (by decide)
  have hbc : ‖b-c‖=D := hpair' 1 2 (by decide)
  refine ⟨a,b,c,hab,hac,hbc,?_⟩
  have hsub : closure Ω ⊆ threeDisks a b c D := by
    intro x hx
    exact ⟨dist_le_of_constantWidth hD.le hw hx (hmem 0),
      dist_le_of_constantWidth hD.le hw hx (hmem 1),
      dist_le_of_constantWidth hD.le hw hx (hmem 2)⟩
  exact constantWidth_eq_of_subset isClosed_closure hc.closure hsub hw
    (reuleaux_has_constantWidth h₂ hD hab hac hbc)
end
end TruncatedCircumradius
