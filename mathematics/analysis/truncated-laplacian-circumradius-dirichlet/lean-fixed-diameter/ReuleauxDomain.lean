import ReuleauxUniqueness
namespace TruncatedCircumradius
open Set Metric
open scoped BigOperators
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

theorem widthWitness_iff_support_sum {K : Set V} (hK : IsCompact K)
    (hne : K.Nonempty) {D : ℝ} (u : V) :
    WidthWitness K D u ↔
      sSup ((fun x => @inner ℝ V _ u x) '' K) +
        sSup ((fun x => @inner ℝ V _ (-u) x) '' K) = D := by
  let f := fun x : V => @inner ℝ V _ u x
  let g := fun x : V => @inner ℝ V _ (-u) x
  obtain ⟨a,ha,ham⟩ := hK.exists_isMaxOn hne (axis u).continuous.continuousOn
  obtain ⟨b,hb,hbm⟩ := hK.exists_isMaxOn hne (axis (-u)).continuous.continuousOn
  have Hf : IsGreatest (f '' K) (f a) :=
    ⟨mem_image_of_mem _ ha,fun _ ⟨x,hx,e⟩ => e ▸ ham hx⟩
  have Hg : IsGreatest (g '' K) (g b) :=
    ⟨mem_image_of_mem _ hb,fun _ ⟨x,hx,e⟩ => e ▸ hbm hx⟩
  change _ ↔ sSup (f '' K)+sSup (g '' K)=D
  rw [Hf.csSup_eq,Hg.csSup_eq]
  have hf (x y : V) : @inner ℝ V _ u (x-y) = f x+g y := by
    dsimp [f,g]; rw [inner_sub_right,inner_neg_left,sub_eq_add_neg]
  constructor
  · intro hw
    obtain ⟨x,hx,y,hy,H⟩ := hw.2
    rw [hf] at H
    have H₂ := hw.1 a ha b hb
    rw [hf] at H₂
    have H₃ : f x+g y ≤ f a+g b := add_le_add (ham hx) (hbm hy)
    linarith
  · intro H
    refine ⟨?_,a,ha,b,hb,by rwa [hf]⟩
    intro x hx y hy
    rw [hf,← H]
    exact add_le_add (ham hx) (hbm hy)

theorem reuleaux_open_is_minimizer (h₂ : Module.finrank ℝ V = 2) {a b c : V}
    {D : ℝ} (hD : 0<D) (hab : ‖b-a‖=D) (hac : ‖c-a‖=D) (hbc : ‖b-c‖=D) :
    let K := threeDisks a b c D
    let Ω := interior K
    IsOpen Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
      closure Ω = K ∧ ConstantWidth (closure Ω) D ∧ Metric.diam Ω=D ∧
      spectralPrincipal Ω = diameterEigenMinimum V D := by
  dsimp only
  let K := threeDisks a b c D
  let Ω := interior K
  have hK : IsCompact K := (isCompact_closedBall a D).inter_right
    (isClosed_closedBall.inter isClosed_closedBall)
  have hcK : Convex ℝ K := (convex_closedBall a D).inter
    ((convex_closedBall b D).inter (convex_closedBall c D))
  let z : Fin 3 → V := ![a,b,c]
  have hdab : dist a b=D := by rw [dist_comm,dist_eq_norm,hab]
  have hdac : dist a c=D := by rw [dist_comm,dist_eq_norm,hac]
  have hdbc : dist b c=D := by rw [dist_eq_norm,hbc]
  have hpa (i j : Fin 3) (hne : i≠j) : dist (z i) (z j)=D := by
    fin_cases i <;> fin_cases j <;>
      simp [z,dist_comm b a,dist_comm c a,dist_comm c b,hdab,hdac,hdbc] at hne ⊢
  have hz (i : Fin 3) : z i ∈ K := by
    fin_cases i <;> simp [z,K,threeDisks,Metric.mem_closedBall,dist_comm b a,
      dist_comm c a,dist_comm c b,hdab,hdac,hdbc,hD.le]
  have hi := affineIndependent_of_positive_equidistant hD hpa
  have hspan := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [h₂])
  have hΩ : Ω.Nonempty := by
    apply hcK.interior_nonempty_iff_affineSpan_eq_top.2
    rw [← top_le_iff,← hspan]
    exact affineSpan_mono ℝ (range_subset_iff.mpr hz)
  have hcl : closure Ω=K :=
    (hcK.closure_interior_eq_closure_of_nonempty_interior hΩ).trans hK.isClosed.closure_eq
  have hwK := reuleaux_has_constantWidth h₂ hD hab hac hbc
  have hdiam : Metric.diam Ω=D := by rw [← Metric.diam_closure,hcl]; exact constantWidth_diam hD hwK inferInstance
  have hbΩ : Bornology.IsBounded Ω := hK.isBounded.subset interior_subset
  have hf : regularFullSimplexIn (closure Ω) D := by
    let e : Fin (Module.finrank ℝ V+1) ≃ Fin 3 := finCongr (by omega)
    exact ⟨z ∘ e, hi.comp_embedding e.toEmbedding,fun i => hcl ▸ hz (e i),
      fun i j hij => hpa (e i) (e j) (fun h => hij (e.injective h))⟩
  exact ⟨isOpen_interior,hcK.interior,hΩ,hbΩ,hcl,hcl ▸ hwK,hdiam,
    (diameter_lower_and_equality isOpen_interior hcK.interior hΩ hbΩ hD hdiam).2.2 hf⟩
end
end TruncatedCircumradius
