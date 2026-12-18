import SimplexIndependent
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
namespace TruncatedCircumradius
open Set
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

def regularFullSimplexIn (K : Set V) (D : ℝ) : Prop :=
  ∃ z : Fin (Module.finrank ℝ V+1) → V,
    AffineIndependent ℝ z ∧ (∀ i, z i ∈ K) ∧ ∀ i j, i ≠ j → dist (z i) (z j)=D

def diameterEigenMinimum (V : Type*) [AddCommGroup V] [Module ℝ V] (D : ℝ) : ℝ :=
  ((Module.finrank ℝ V+1:ℕ):ℝ)/(2*(Module.finrank ℝ V:ℝ)) * (Real.pi^2/D^2)

theorem diameter_lower_and_equality {Ω : Set V} (ho : IsOpen Ω)
    (hc : Convex ℝ Ω) (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω)
    {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam Ω = D) :
    diameterEigenMinimum V D ≤ spectralPrincipal Ω ∧
      (spectralPrincipal Ω = diameterEigenMinimum V D ↔ regularFullSimplexIn (closure Ω) D) := by
  let K := closure Ω
  have hK : IsCompact K := hb.isCompact_closure
  have hnK : K.Nonempty := hne.closure
  have hdK : Metric.diam K = D := (Metric.diam_closure Ω).trans hdiam
  have hdist (x : V) (hx : x ∈ K) (y : V) (hy : y ∈ K) : dist x y ≤ D :=
    hdK ▸ Metric.dist_le_diam_of_mem hK.isBounded hx hy
  have H := compact_jung_upper_eq hK hnK hD hdist
  have ht := spectral_principal_equals_circumradius ho hc hne hb
  obtain ⟨c,hcR,_⟩ := exists_enclosing_center hK hnK
  obtain ⟨_,_,_,hbound⟩ := radiusFrom_attained hK hnK c
  have hp := radius_strict_inside ho (fun x hx => hbound x (subset_closure hx))
  obtain ⟨x,hx⟩ := hne
  let r := circumradius K
  have hr : 0 < r := ((norm_nonneg _).trans_lt (hp x hx)).trans_eq hcR
  let n : ℝ := Module.finrank ℝ V
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℝ V)
  let U := D^2*(1-(n+1)⁻¹)
  have hU : U = D^2*n/(n+1) := by
    dsimp [U]; field_simp [show n+1 ≠ 0 by positivity]; ring
  have hu0 : 0 < U := by rw [hU]; positivity
  have hM : diameterEigenMinimum V D = Real.pi^2/(2*U) := by
    unfold diameterEigenMinimum
    push_cast
    change ((n+1)/(2*n))*(Real.pi^2/D^2) = _
    rw [hU]
    field_simp [hD.ne',hn.ne',show n+1 ≠ 0 by positivity]
  have hSpec : spectralPrincipal Ω = Real.pi^2/(2*(2*r^2)) := by
    rw [ht]
    change _ / (4*r^2) = _
    ring
  have hh : 2*r^2 ≤ U := by simpa [U,n,Nat.cast_add] using H.1
  have hpi : 0 < Real.pi^2 := pow_pos Real.pi_pos 2
  refine ⟨?_,?_⟩
  · rw [hM,hSpec]
    exact div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith)
  · rw [hM,hSpec]
    constructor
    · intro E
      have hs : 2*r^2=U := by
        have hden1 : 0 < 2*(2*r^2) := by positivity
        have hden2 : 0 < 2*U := by positivity
        have hh' := (div_eq_div_iff hden1.ne' hden2.ne').1 E
        nlinarith [mul_eq_zero.mp (show Real.pi^2*(2*U-2*(2*r^2))=0 by linarith [hh'])]
      obtain ⟨z,hz,hpair⟩ := H.2 (by simpa [U,n,Nat.cast_add] using hs)
      exact ⟨z,affineIndependent_of_positive_equidistant hD hpair,hz,hpair⟩
    · rintro ⟨z,_,hz,hpair⟩
      have H' := radius_lower_of_fullEquidistant hK hnK ⟨z,hz,hpair⟩
      have hle : U ≤ 2*r^2 := by simpa [U,n,Nat.cast_add] using H'
      rw [hh.antisymm hle]

theorem diameter_minimum_attained (D : ℝ) (hD : 0 < D) :
    ∃ Ω : Set V, IsOpen Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
      Metric.diam Ω = D ∧ spectralPrincipal Ω = diameterEigenMinimum V D := by
  obtain ⟨p,hp⟩ := exists_regular_points (V:=V) D hD
  have hi := affineIndependent_of_positive_equidistant hD hp
  let K := convexHull ℝ (Set.range p)
  let Ω := interior K
  have hk : Convex ℝ K := convex_convexHull _ _
  have hkc : IsCompact K := compact_convexHull_of_compact (Set.finite_range _).isCompact
  have hno : Ω.Nonempty := by
    apply hk.interior_nonempty_iff_affineSpan_eq_top.2
    rw [affineSpan_convexHull]
    exact hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (Fintype.card_fin _)
  have hcl : closure Ω = K := (hk.closure_interior_eq_closure_of_nonempty_interior hno).trans hkc.isClosed.closure_eq
  have hD' : Metric.diam (Set.range p) = D := by
    have hR := (Set.finite_range p).isBounded
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le hD.le
      rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩
      by_cases h : i=j
      · subst j; simpa using hD.le
      · exact (hp _ _ h).le
    · have hdim : 0 < Module.finrank ℝ V := Module.finrank_pos
      let i : Fin (Module.finrank ℝ V+1) := ⟨0,by omega⟩
      let j : Fin (Module.finrank ℝ V+1) := ⟨1,by omega⟩
      have hij : i ≠ j := fun H => by simpa [i,j] using congrArg Fin.val H
      rw [← hp i j hij]
      exact Metric.dist_le_diam_of_mem hR (mem_range_self _) (mem_range_self _)
  have hdom : Metric.diam Ω = D := by
    rw [← Metric.diam_closure,hcl,convexHull_diam]
    exact hD'
  have hb : Bornology.IsBounded Ω := hkc.isBounded.subset interior_subset
  have hf : regularFullSimplexIn (closure Ω) D := by
    rw [hcl]
    exact ⟨p,hi,fun i => subset_convexHull ℝ _ (mem_range_self i),hp⟩
  exact ⟨Ω,isOpen_interior,hk.interior,hno,hb,hdom,
    (diameter_lower_and_equality isOpen_interior hk.interior hno hb hD hdom).2.2 hf⟩
end
end TruncatedCircumradius
