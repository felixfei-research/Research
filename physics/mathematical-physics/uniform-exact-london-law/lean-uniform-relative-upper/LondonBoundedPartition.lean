import LondonNuclearEdges
open Set Filter Finset Metric
open scoped BigOperators Topology
namespace LondonUniform
noncomputable section
variable {I : Type*} [LinearOrder I]

def smallEnd (s : I→ℝ) (e : I×I) := if s e.1 ≤ s e.2 then e.1 else e.2

def largeEnd (s : I→ℝ) (e : I×I) := if s e.1 ≤ s e.2 then e.2 else e.1

theorem oriented_ends (s : I→ℝ) (e : I×I) :
    (smallEnd s e=e.1 ∧ largeEnd s e=e.2) ∨ (smallEnd s e=e.2 ∧ largeEnd s e=e.1) := by
  unfold smallEnd largeEnd
  split <;> simp

theorem smallEnd_small (s : I→ℝ) (e : I×I) :
    s (smallEnd s e) = min (s e.1) (s e.2) ∧ s (smallEnd s e) ≤ s (largeEnd s e) := by
  unfold smallEnd largeEnd
  split <;> simp_all [min_eq_left,min_eq_right,le_of_not_ge]

theorem far_weight_dyadic
    (F : Finset I) (x : I→E3) (s : I→ℝ) (hs : ∀ i,0<s i)
    (hNearest : ∀ i∈F,∀ j∈F,i≠j → s i≤dist (x i) (x j))
    (hSum : (∑ i∈F,((s i)^6)⁻¹)≤2*W6 F x)
    (Q : ℝ) (hQ : 1≤Q) :
    (∑ e∈(edges F).filter (fun e => Q*min (s e.1) (s e.2)<dist (x e.1) (x e.2)),
      wPair x 6 e) ≤ (500/Q^3)*W6 F x := by
  classical
  let far := (edges F).filter (fun e => Q*min (s e.1) (s e.2)<dist (x e.1) (x e.2))
  have hQp : 0<Q := zero_lt_one.trans_le hQ
  have hpairs e (he : e∈edges F) := (mem_filter.1 he)
  have hFar e (he : e∈far) :
      smallEnd s e∈F ∧ largeEnd s e∈F ∧ smallEnd s e≠largeEnd s e ∧
      Q*s (smallEnd s e)<dist (x (largeEnd s e)) (x (smallEnd s e)) ∧
      wPair x 6 e = ((dist (x (largeEnd s e)) (x (smallEnd s e)))^6)⁻¹ := by
    have hp := hpairs e (mem_filter.1 he).1
    have hh := (mem_filter.1 he).2
    have hE := Finset.mem_product.1 hp.1
    have hu := (smallEnd_small s e).1
    rw [← hu] at hh
    rcases oriented_ends s e with h|h
    · rw [h.1] at hh
      rw [h.1,h.2]
      rw [dist_comm (x e.2) (x e.1)]
      exact ⟨hE.1,hE.2,hp.2.ne,hh,rfl⟩
    · rw [h.1] at hh
      rw [h.1,h.2]
      exact ⟨hE.2,hE.1,hp.2.ne',hh,rfl⟩
  change (∑ e∈far,wPair x 6 e) ≤ _
  rw [← sum_fiberwise_of_maps_to (fun e he => (hFar e he).1)]
  have hRow i (hi : i∈F) :
      (∑ e∈far.filter (fun e => smallEnd s e=i),wPair x 6 e) ≤
        (250/Q^3)*((s i)^6)⁻¹ := by
    let P := far.filter (fun e => smallEnd s e=i)
    let partner := P.image (largeEnd s)
    have hInj : Set.InjOn (largeEnd s) (↑P) := by
      intro e he f hf hef
      have he' := mem_filter.1 he
      have hf' := mem_filter.1 hf
      have hltE := (hpairs e (mem_filter.1 he'.1).1).2
      have hltF := (hpairs f (mem_filter.1 hf'.1).1).2
      have hsEq := he'.2.trans hf'.2.symm
      rcases oriented_ends s e with h1|h1 <;> rcases oriented_ends s f with h2|h2
      · exact Prod.ext (h1.1.symm.trans (hsEq.trans h2.1)) (h1.2.symm.trans (hef.trans h2.2))
      · exfalso
        rw [h1.1,h2.1] at hsEq
        rw [h1.2,h2.2] at hef
        exact (lt_asymm hltE (hef ▸ hsEq ▸ hltF))
      · exfalso
        rw [h1.1,h2.1] at hsEq
        rw [h1.2,h2.2] at hef
        exact (lt_asymm hltE (hef ▸ hsEq ▸ hltF))
      · exact Prod.ext (h1.2.symm.trans (hef.trans h2.2)) (h1.1.symm.trans (hsEq.trans h2.1))
    have hS (j : I) (hj : j∈partner) : j∈F ∧ s i≤s j ∧ Q*s i≤dist (x j) (x i) := by
      obtain ⟨e,he,rfl⟩ := mem_image.1 hj
      have he' := mem_filter.1 he
      exact ⟨(hFar e he'.1).2.1,he'.2 ▸ (smallEnd_small s e).2,
        he'.2 ▸ (hFar e he'.1).2.2.2.1.le⟩
    have hW : (∑ e∈P,wPair x 6 e) = ∑ j∈partner,((dist (x j) (x i))^6)⁻¹ := by
      unfold partner
      rw [sum_image hInj]
      apply sum_congr rfl
      intro e he
      have he' := mem_filter.1 he
      simpa only [he'.2] using (hFar e he'.1).2.2.2.2
    change (∑ e∈P,wPair x 6 e) ≤ _
    rw [hW]
    have hh := shell_tail_row_sum partner x (x i) (s i) (Q*s i) (hs i)
      (le_mul_of_one_le_left (hs i).le hQ) (k:=6) (by decide)
      (fun j hj k hk hjk => (hS j hj).2.1.trans
        (hNearest j (hS j hj).1 k (hS k hk).1 hjk))
      (fun j hj => (hS j hj).2.2)
    convert hh using 1
    field_simp
    <;> ring
  calc
    _ ≤ ∑ i∈F,(250/Q^3)*((s i)^6)⁻¹ := sum_le_sum hRow
    _ = (250/Q^3)*(∑ i∈F,((s i)^6)⁻¹) := (mul_sum ..).symm
    _ ≤ (250/Q^3)*(2*W6 F x) := mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by ring

theorem bounded_grouping_retains_actual_W6
    (ε : ℝ) (hε : 0<ε) :
    ∃ M : ℝ, ∀ (F : Finset I) (x : I→E3) (R : ℝ) (_hR : 0<R) (_hN : 2≤F.card)
      (_hSep : ∀ i∈F,∀ j∈F,i≠j → R≤dist (x i) (x j)),
    ∃ G : I → ℤ × (Fin 3→ℤ),
      (∀ j, ((F.filter (fun i=>G i=j)).card:ℝ)≤M) ∧
      (1-ε)*W6 F x ≤ ∑ e∈(edges F).filter (fun e=>G e.1=G e.2),wPair x 6 e := by
  let Q : ℝ := 1+1500/ε
  let B : ℝ := 1+3*Real.log Q/ε
  let K : ℝ := 9/ε
  have hQ : 1≤Q := by unfold Q; linarith [div_pos (by norm_num : (0:ℝ)<1500) hε]
  have hlog : 0≤Real.log Q := Real.log_nonneg hQ
  have hBp : 0<B := by unfold B; positivity
  have hK : 0<K := by unfold K; positivity
  refine ⟨(6*K*Q*Real.exp B+1)^3,?_⟩
  intro F x R hR hN hSep
  obtain ⟨s,hs,hsR,hNearest,hSum⟩ := nearest_site_distances F x R hR hN hSep
  let near := (edges F).filter (fun e => dist (x e.1) (x e.2)≤Q*min (s e.1) (s e.2))
  have hne e (he : e∈near) := (mem_filter.1 ((mem_filter.1 he).1)).2.ne
  have hEnds e (he : e∈near) := Finset.mem_product.1 (mem_filter.1 (mem_filter.1 he).1).1
  obtain ⟨G,hG,hLoss⟩ := actual_two_grid_near_grouping F x s hs hNearest near Prod.fst Prod.snd
    (wPair x 6) (fun e he => (hEnds e he).1) (fun e he => (hEnds e he).2) hne
    (fun j _ => by unfold wPair; positivity) Q B K hQ hBp hK (fun e he => (mem_filter.1 he).2)
  refine ⟨G,hG,?_⟩
  let far := (edges F).filter (fun e => Q*min (s e.1) (s e.2)<dist (x e.1) (x e.2))
  have hFar := far_weight_dyadic F x s hs hNearest hSum Q hQ
  have hFrac : 500/Q^3≤ε/3 := by
    have hQp : 0<Q := zero_lt_one.trans_le hQ
    have hCube : Q≤Q^3 := by simpa using pow_le_pow_right₀ hQ (by decide : (1:ℕ)≤3)
    calc
      _ ≤ 500/Q := div_le_div_of_nonneg_left (by norm_num) hQp hCube
      _ ≤ _ := (div_le_iff₀ hQp).2 (by unfold Q; field_simp; nlinarith)
  have hFracB : Real.log Q/B≤ε/3 := (div_le_iff₀ hBp).2 (by unfold B; field_simp; nlinarith)
  have hFracK : 3/K = ε/3 := by unfold K; field_simp; ring
  have hav : ∑ e∈near,wPair x 6 e ≤ W6 F x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by unfold wPair; positivity)
  have hNon : 0≤W6 F x := W6_nonnegative F x
  have hD : (∑ e∈edges F, if G e.1≠G e.2 then wPair x 6 e else 0) ≤ ε*W6 F x := by
    have hSplit : (∑ e∈edges F, if G e.1≠G e.2 then wPair x 6 e else 0) =
        (∑ e∈near,if G e.1≠G e.2 then wPair x 6 e else 0) +
        (∑ e∈far,if G e.1≠G e.2 then wPair x 6 e else 0) := by
      symm
      simpa only [near,far,not_le] using sum_filter_add_sum_filter_not (edges F)
        (fun e => dist (x e.1) (x e.2)≤Q*min (s e.1) (s e.2))
        (fun e => if G e.1≠G e.2 then wPair x 6 e else 0)
    rw [hSplit]
    have hFF : (∑ e∈far,if G e.1≠G e.2 then wPair x 6 e else 0) ≤
        (500/Q^3)*W6 F x := by
      apply le_trans _ hFar
      apply sum_le_sum
      intro e _
      split
      · exact le_rfl
      · unfold wPair; positivity
    have hNN := hLoss.trans (mul_le_mul_of_nonneg_left hav (by positivity :
      0 ≤ Real.log Q/B+3/K))
    rw [hFracK] at hNN
    nlinarith [mul_le_mul_of_nonneg_right hFrac hNon, mul_le_mul_of_nonneg_right hFracB hNon]
  have hW := sum_filter_add_sum_filter_not (edges F) (fun e=>G e.1=G e.2) (wPair x 6)
  rw [sum_filter (s := edges F) (p := fun e=>¬G e.1=G e.2)] at hW
  unfold W6 at hD ⊢
  nlinarith

#print axioms far_weight_dyadic
#print axioms bounded_grouping_retains_actual_W6
end
end LondonUniform
