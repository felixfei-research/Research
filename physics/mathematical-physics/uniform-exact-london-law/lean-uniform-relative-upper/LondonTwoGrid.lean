import LondonGridGeometry
open Set Filter Finset Metric
open scoped BigOperators Topology
namespace LondonUniform
noncomputable section

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

theorem actual_two_grid_near_grouping
    (F : Finset I) (x : I→E3) (s : I→ℝ)
    (hs : ∀ i, 0<s i)
    (hNearest : ∀ i∈F,∀ j∈F,i≠j → s i≤dist (x i) (x j))
    (E : Finset J) (l r : J→I) (w : J→ℝ)
    (hL : ∀ e∈E,l e∈F) (hR : ∀ e∈E,r e∈F) (hNe : ∀ e∈E,l e≠r e)
    (hw : ∀ e∈E,0≤w e)
    (Q B K : ℝ) (hQ : 1≤Q) (hB : 0<B) (hK : 0<K)
    (hNear : ∀ e∈E,dist (x (l e)) (x (r e))≤Q*min (s (l e)) (s (r e))) :
    ∃ G : I → ℤ × (Fin 3 → ℤ),
      (∀ j, ((F.filter (fun i => G i=j)).card:ℝ)≤(6*K*Q*Real.exp B+1)^3) ∧
      (∑ e∈E,if G (l e)≠G (r e) then w e else 0) ≤
        (Real.log Q/B+3/K) * ∑ e∈E,w e := by
  classical
  have hQp : 0<Q := zero_lt_one.trans_le hQ
  obtain ⟨t₁,_,hCut₁⟩ := exists_shift_bounded_weighted_loss E w
    (fun e => Real.log (s (l e))/B) (fun e => Real.log (s (r e))/B) hw
  let bin (i : I) := logBin B t₁ (s i)
  let E₁ := E.filter (fun e => bin (l e)=bin (r e))
  let base (i : I) := binScale B t₁ (bin i)
  let L (i : I) := K*Q*Real.exp B*base i
  have hBase i : 0<base i := Real.exp_pos _
  have hLp i : 0<L i := mul_pos (mul_pos (mul_pos hK hQp) (Real.exp_pos _)) (hBase i)
  have hBaseEq {i j : I} (hh : bin i=bin j) : base i=base j := congrArg (binScale B t₁) hh
  have hLEq {i j : I} (hh : bin i=bin j) : L i=L j := congrArg (fun a => K*Q*Real.exp B*a) (hBaseEq hh)
  have hWindow (i : I) : base i≤s i ∧ s i < Real.exp B*base i := same_log_scale_window B t₁ (s i) hB (hs i)
  have hC₁ : (∑ e∈E,if bin (l e)≠bin (r e) then w e else 0) ≤ Real.log Q/B * ∑ e∈E,w e := by
    apply hCut₁.trans
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    rw [mul_comm (Real.log Q/B)]
    apply mul_le_mul_of_nonneg_left _ (hw e he)
    rw [← sub_div,abs_div,abs_of_pos hB]
    apply div_le_div_of_nonneg_right _ hB.le
    exact log_ratio_bound _ _ _ _ (hs _) (hs _) hQ (hNearest _ (hL e he) _ (hR e he) (hNe e he))
      (by rw [dist_comm]; exact hNearest _ (hR e he) _ (hL e he) (hNe e he).symm) (hNear e he)
  let D : Finset (J × Fin 3) := E₁.product univ
  let u (z : J × Fin 3) := x (l z.1) z.2 / L (l z.1)
  let v (z : J × Fin 3) := x (r z.1) z.2 / L (r z.1)
  obtain ⟨t₂,_,hCut₂⟩ := exists_shift_bounded_weighted_loss D (w ∘ Prod.fst) u v
    (fun z hz => hw z.1 (mem_filter.1 (mem_product.1 hz).1).1)
  let geom (i : I) (j : Fin 3) : ℤ := ⌊x i j/L i+t₂⌋
  let G (i : I) := (bin i,geom i)
  have hCut₂' : (∑ j∈D,if ⌊u j+t₂⌋≠⌊v j+t₂⌋ then w j.1 else 0) ≤
      (3/K)*∑ e∈E,w e := by
    apply hCut₂.trans
    calc
      _ ≤ ∑ j∈D,w j.1/K := by
        apply sum_le_sum
        intro j hj
        have hj' := (mem_product.1 hj).1
        have he := (mem_filter.1 hj').1
        have hBin := (mem_filter.1 hj').2
        have hDist : dist (x (l j.1)) (x (r j.1)) ≤ Q*Real.exp B*base (l j.1) := by
          apply (hNear j.1 he).trans
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hWindow _).2.le) hQp.le
        have hCoord : |x (l j.1) j.2-x (r j.1) j.2|≤dist (x (l j.1)) (x (r j.1)) := by
          rw [dist_eq_norm,← Real.norm_eq_abs]
          exact PiLp.norm_apply_le (x (l j.1)-x (r j.1)) j.2
        have hb : |u j-v j|≤1/K := by
          unfold u v
          rw [← hLEq hBin,← sub_div,abs_div,abs_of_pos (hLp _)]
          exact (div_le_iff₀ (hLp _)).2 (by
            have hh : 1/K*L (l j.1)= Q*Real.exp B*base (l j.1) := by
              unfold L
              field_simp
            rw [hh]
            exact hCoord.trans hDist)
        change w j.1*|u j-v j| ≤ _
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hb (hw _ he)
      _ = (3/K)*∑ e∈E₁,w e := by
        change (∑ j ∈ E₁ ×ˢ (univ : Finset (Fin 3)),w j.1/K) = _
        rw [sum_product E₁ (univ : Finset (Fin 3)) (fun j : J×Fin 3 => w j.1/K)]
        simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        rw [mul_sum]
        apply sum_congr rfl
        intro e _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e he _ => hw e he)) (by positivity)
  have hFinalLoss :
      (∑ e∈E,if G (l e)≠G (r e) then w e else 0) ≤
        (∑ e∈E,if bin (l e)≠bin (r e) then w e else 0)+
          (∑ j∈D,if ⌊u j+t₂⌋≠⌊v j+t₂⌋ then w j.1 else 0) := by
    change _ ≤ _ + (∑ j∈E₁ ×ˢ (univ : Finset (Fin 3)),if ⌊u j+t₂⌋≠⌊v j+t₂⌋ then w j.1 else 0)
    rw [sum_product E₁ (univ : Finset (Fin 3)) (fun j : J×Fin 3 => if ⌊u j+t₂⌋≠⌊v j+t₂⌋ then w j.1 else 0)]
    unfold E₁
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro e he
    by_cases hbin : bin (l e)=bin (r e)
    · simp only [hbin,ne_eq,not_true_eq_false,if_false,if_true,zero_add]
      by_cases hgeo : geom (l e)=geom (r e)
      · have eqG : G (l e)=G (r e) := Prod.ext hbin hgeo
        simp only [eqG,ne_eq,not_true_eq_false,if_false]
        exact sum_nonneg fun j _ => by split <;> simpa using (hw e he)
      · have neqG : G (l e)≠G (r e) := fun h => hgeo (congrArg Prod.snd h)
        simp only [ne_eq,neqG,not_false_eq_true,if_true]
        have hj : ∃ j, geom (l e) j≠geom (r e) j := by
          by_contra hn
          apply hgeo
          funext j
          exact not_not.mp (not_exists.mp hn j)
        obtain ⟨j,hj⟩ := hj
        exact single_le_sum (f := fun i : Fin 3 => if ⌊u (e,i)+t₂⌋≠⌊v (e,i)+t₂⌋ then w e else 0)
          (fun i _ => ite_nonneg (hw e he) le_rfl) (mem_univ j) |>.trans' (by
            have hji : ⌊u (e,j)+t₂⌋≠⌊v (e,j)+t₂⌋ := hj
            rw [if_pos hji])
    · have neqG : G (l e)≠G (r e) := fun h => hbin (congrArg Prod.fst h)
      simp [neqG,hbin]
  refine ⟨G,?_,hFinalLoss.trans ?_⟩
  · intro j
    let X := F.filter (fun i=>G i=j)
    by_cases he : X.Nonempty
    · obtain ⟨i,hi⟩ := he
      have eqBin f (hf : f∈X) : bin f=bin i :=
        congrArg Prod.fst ((mem_filter.1 hf).2.trans (mem_filter.1 hi).2.symm)
      have eqGeom f (hf : f∈X) : geom f=geom i :=
        congrArg Prod.snd ((mem_filter.1 hf).2.trans (mem_filter.1 hi).2.symm)
      have hp : (X.card:ℝ)*(base i/2)^3 ≤ (3*L i+base i/2)^3 :=
        packing_by_disjoint_balls X x (x i) (base i) (3*L i) (hBase i) (mul_nonneg (by norm_num) (hLp i).le)
          (fun f hf g hg hfg => (by rw [←hBaseEq (eqBin f hf)]; exact (hWindow f).1 : base i≤s f).trans
            (hNearest f (mem_filter.1 hf).1 g (mem_filter.1 hg).1 hfg))
          (fun f hf => cubic_grid_same_cell_dist (L i) t₂ (hLp i) (x f) (x i) (fun q => by
            have hh := congrFun (eqGeom f hf) q
            unfold geom at hh
            rwa [hLEq (eqBin f hf)] at hh))
      have hB' : 0<(base i/2)^3 := pow_pos (div_pos (hBase i) (by norm_num)) _
      apply (mul_le_mul_iff_of_pos_right hB').1
      calc
        _ ≤ _ := hp
        _ = (6*K*Q*Real.exp B+1)^3*(base i/2)^3 := by unfold L; ring
    · have h0 : X = ∅ := not_nonempty_iff_eq_empty.1 he
      change (X.card:ℝ)≤_
      rw [h0,Finset.card_empty,Nat.cast_zero]
      positivity
  · rw [add_mul]
    exact add_le_add hC₁ hCut₂'

#print axioms actual_two_grid_near_grouping
end
end LondonUniform
