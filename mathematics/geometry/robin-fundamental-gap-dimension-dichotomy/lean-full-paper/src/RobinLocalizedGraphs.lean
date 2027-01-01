import RobinIntervalConvexTrim
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1200000
def localizedRoof (K : DiameterAlignedBody) (β : ℝ) (hβ : 0<β) (s:ℝ):=
  K.roof (localizedAxial K β hβ s)/alignedThickness K
def localizedFloor (K : DiameterAlignedBody) (β : ℝ) (hβ : 0<β) (s:ℝ):=
  K.floor (localizedAxial K β hβ s)/alignedThickness K
theorem localized_graphs_on_interval (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) {a b : ℝ}
    (hI : ∀ s∈Icc a b,localizedAxial K β hβ s∈Ioo (0:ℝ) 1) :
    ConcaveOn ℝ (Icc a b) (localizedRoof K β hβ) ∧ ConvexOn ℝ (Icc a b) (localizedFloor K β hβ) ∧
    ∀ s∈Icc a b,0≤localizedRoof K β hβ s ∧ localizedRoof K β hβ s≤1 ∧
      -1≤localizedFloor K β hβ s ∧ localizedFloor K β hβ s≤0 := by
  have he:0<alignedThickness K:=(aligned_thickness_spec K).2.1
  have hEq (x y p q : ℝ) (h:p+q=1) :
      localizedAxial K β hβ (p*x+q*y)=p*localizedAxial K β hβ x+q*localizedAxial K β hβ y:=by
    unfold localizedAxial; nlinarith [congrArg (fun t=>t*localizedCenter K β hβ) h]
  refine ⟨⟨convex_Icc _ _,?_⟩,⟨convex_Icc _ _,?_⟩,?_⟩
  · intro x hx y hy p q hp hq hpq
    have H:=K.roof_concave.2 (Ioo_subset_Icc_self (hI x hx)) (Ioo_subset_Icc_self (hI y hy)) hp hq hpq
    simp only [smul_eq_mul] at H ⊢
    unfold localizedRoof
    rw [hEq x y p q hpq,←mul_div_assoc,←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right H he.le
  · intro x hx y hy p q hp hq hpq
    have H:=K.floor_convex.2 (Ioo_subset_Icc_self (hI x hx)) (Ioo_subset_Icc_self (hI y hy)) hp hq hpq
    simp only [smul_eq_mul] at H ⊢
    unfold localizedFloor
    rw [hEq x y p q hpq,←mul_div_assoc,←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right H he.le
  · intro s hs
    have H:=Ioo_subset_Icc_self (hI s hs)
    have hr:0≤K.roof (localizedAxial K β hβ s):=K.roof_nonnegative H
    have hf:K.floor (localizedAxial K β hβ s)≤0:=K.floor_nonpositive H
    have hM:K.width (localizedAxial K β hβ s)≤alignedThickness K:=(aligned_thickness_spec K).2.2 _ H
    change K.roof _-K.floor _≤_ at hM
    unfold localizedRoof localizedFloor
    exact ⟨div_nonneg hr he.le,(div_le_one he).mpr (by linarith),
      (le_div_iff₀ he).mpr (by linarith),div_nonpos_of_nonpos_of_nonneg hf he.le⟩
theorem localized_graph_trim_lip (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) {a b δ : ℝ}
    (hab:a<b) (hδ:0<δ)
    (hI : ∀ s∈Icc a b,localizedAxial K β hβ s∈Ioo (0:ℝ) 1) :
    LipschitzOnWith (1/δ).toNNReal (localizedRoof K β hβ) (Icc (a+δ) (b-δ)) ∧
    LipschitzOnWith (1/δ).toNNReal (localizedFloor K β hβ) (Icc (a+δ) (b-δ)) := by
  obtain ⟨hR,hF,hB⟩:=localized_graphs_on_interval K hβ hI
  refine ⟨concave_bounded_interval_trim hab hδ zero_le_one hR (fun x hx=>⟨(hB x hx).1,(hB x hx).2.1⟩),?_⟩
  have H:=concave_bounded_interval_trim hab hδ zero_le_one hF.neg (fun x hx=>⟨by change 0≤ -localizedFloor K β hβ x; linarith [(hB x hx).2.2.2],by change -localizedFloor K β hβ x≤1; linarith [(hB x hx).2.2.1]⟩)
  simpa only [Pi.neg_apply,neg_neg] using H.neg
theorem localized_width_eq_graphs (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) (s:ℝ) :
    localizedWidth K β hβ s=localizedRoof K β hβ s-localizedFloor K β hβ s := by
  unfold localizedWidth localizedRoof localizedFloor DiameterAlignedBody.width
  rw [sub_div]
#print axioms localized_graphs_on_interval
#print axioms localized_graph_trim_lip
#print axioms localized_width_eq_graphs
end RobinFull
