import FA1FFinalTimeScales
open Filter
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine

private lemma chart_center_distance (j : ℤ) (r k : ℕ) (hk : 0<k) (b : Fin k×Bool) :
    let M := ringQuarter r k
    let l := j-2*(M:ℤ)
    |(blockCenterFamily l r b:ℝ)-(j:ℝ)| ≤ 2*(M:ℝ) := by
  dsimp only
  let M := ringQuarter r k
  let l := j-2*(M:ℤ)
  have hM := ringQuarter_pos r hk
  have hm : 0<4*(M:ℤ) := by exact_mod_cast (show 0<4*M by positivity)
  let v := blockCenterFamily l r b
  have B : ballInBlock hm (equalRingBlock l r b.1) v r := by
    unfold v blockCenterFamily
    split
    · exact (equal_blocks_actual_ball_geometry l r hm b.1).1
    · exact (equal_blocks_actual_ball_geometry l r hm b.1).2.1
  have G := mem_cyclicSites.mp (B v ((mem_ballSites v v r).mpr (by simp))).1
  have K : j-2*(M:ℤ)≤v ∧ v≤j+2*(M:ℤ) := by
    dsimp [l] at G
    omega
  apply abs_le.mpr
  have K₁ : (j:ℝ)-2*(M:ℝ)≤(v:ℝ) := by exact_mod_cast K.1
  have K₂ : (v:ℝ)≤(j:ℝ)+2*(M:ℝ) := by exact_mod_cast K.2
  exact ⟨by linarith only [K₁],by linarith only [K₂]⟩

set_option maxHeartbeats 3000000 in
/-- Theorem 1, deterministic initial state: the actual infinite line,
every q in the open unit interval, arbitrary bounded cylinder tests
with fixed finite support and every sufficiently large real time.
The last four inputs are the named finite analytic results, not the
FA-1f equilibration claim. -/
theorem actual_FA1f_local_equilibrium_all_densities {q : ℝ} (hq : 0<q) (hQ : q<1)
    (gap : NamedFlatBlockGap q) (compare : NamedFiniteEntropyVariance)
    (tensor : NamedFiniteTensorization) (spec : NamedFiniteSpectralGross)
    (K : Finset ℤ) (j : ℤ) :
    ∃ B c C T : ℝ, 0<B ∧ 0<c ∧ 0<C ∧ 0<T ∧
      ∀ t≥T, ∀ (f : LayoutObs), DependsOn f K → ∀ x : Layout,
        (∃ u : ℤ, x u=true ∧ |(u:ℝ)-(j:ℝ)|≤t/B) →
      |lineLimit q t f x-finiteBernCylinderMean q K f|≤C*‖f‖*Real.exp (-c*t) := by
  obtain ⟨e,c,C,L₀,γ,he,hc,hC,hL₀,hγ,Hgood⟩ := actual_line_final_good_state_estimate hq hQ gap compare tensor spec
  obtain ⟨A,hA,d,D,hd,hD,Hscale⟩ := actual_final_scale_exponential hq hQ he hc hC hγ K.card
  obtain ⟨b,g,G,G₀,hb,hg,hG,hG₀,Hprep⟩ := actual_line_gap_linear_cone hq hQ
  let k := A^2
  have hk : 0<k := by dsimp [k]; positivity
  let W : ℝ := 1+2*(A:ℝ)+48*(k:ℝ)/b
  have hW : 0<W := by dsimp [W]; positivity
  have W₁ : 2*(A:ℝ)≤W := by
    have E : 0≤48*(k:ℝ)/b := by positivity
    dsimp [W]; linarith only [E]
  have W₂ : 48*(k:ℝ)≤b*W := by
    have E : 0≤b*(1+2*(A:ℝ)) := by positivity
    have F : b*(48*(k:ℝ)/b)=48*(k:ℝ) := by field_simp
    dsimp [W]
    nlinarith only [E,F]
  let N := K.sup (fun a=>Int.natAbs (a-j))
  let R₀ : ℝ := 20*(1+L₀+G₀+(N:ℝ))
  have hR₀ : 0<R₀ := by dsimp [R₀]; positivity
  have hR₀' : 20≤R₀ := by dsimp [R₀]; nlinarith only [hL₀.le,hG₀.le,(Nat.cast_nonneg N : (0:ℝ)≤N)]
  let T := 2*W*R₀
  let B := 4/b
  let c' := min d (g/20)
  have hc' : 0<c' := lt_min hd (by positivity)
  let D' := D+4*(k:ℝ)*G
  refine ⟨B,c'/(2*W),D',T,by dsimp [B]; positivity,by positivity,by dsimp [D']; positivity,
    by dsimp [T]; positivity,?_⟩
  intro t ht f hF x Hseed
  have ht0 : 0<t := (show 0<T by dsimp [T]; positivity).trans_le ht
  obtain ⟨u,hu,hdist⟩ := Hseed
  let r : ℕ := ⌊t/W⌋₊
  let M := ringQuarter r k
  let δ : ℝ := (A:ℝ)*r
  let s := t-δ
  let l : ℤ := j-2*(M:ℤ)
  let u₀ : (Fin k×Bool)→ℤ := blockCenterFamily l r
  have hRatio : 2*R₀≤t/W := (le_div_iff₀ hW).mpr (by dsimp [T] at ht; linarith only [ht])
  have hrU : (r:ℝ)≤t/W := Nat.floor_le (by positivity)
  have hrLT : t/W<(r:ℝ)+1 := Nat.lt_floor_add_one _
  have hrD : t/(2*W)≤(r:ℝ) := by
    have E : t/(2*W)=(t/W)/2 := by field_simp
    rw [E]
    linarith only [hRatio,hrLT,hR₀']
  have hR : R₀≤(r:ℝ) := by
    have E : t/(2*W)=(t/W)/2 := by field_simp
    rw [E] at hrD
    linarith only [hRatio,hrD]
  have hr20 : (20:ℝ)≤r := hR₀'.trans hR
  have hrpos : 0<r := by exact_mod_cast (show (0:ℝ)<r by linarith only [hr20])
  have hr1 : 1≤r := hrpos
  have hRclip : L₀≤(r:ℝ) := by dsimp [R₀] at hR; nlinarith only [hR,hL₀.le,hG₀.le,(Nat.cast_nonneg N : (0:ℝ)≤N)]
  have hN : N≤r := by
    exact_mod_cast (show (N:ℝ)≤r by dsimp [R₀] at hR; nlinarith only [hR,hL₀.le,hG₀.le,(Nat.cast_nonneg N : (0:ℝ)≤N)])
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have Rtimes : (r:ℝ)*W≤t := (le_div_iff₀ hW).mp hrU
  have half : δ≤t/2 := by
    have E := mul_le_mul_of_nonneg_right W₁ (show 0≤(r:ℝ) by positivity)
    dsimp [δ]
    linarith only [Rtimes,E]
  have hs : 0≤s := by dsimp [s]; linarith only [half,ht0.le]
  have hsδ : s+δ=t := by dsimp [s]; ring
  have M_eq : (M:ℝ)=(2*(r:ℝ)+1)*(k:ℝ) := by simp [M,ringQuarter]
  have Mup : (M:ℝ)≤3*(k:ℝ)*(r:ℝ) := by
    rw [M_eq]
    nlinarith only [mul_nonneg (show 0≤(r:ℝ)-1 by linarith only [hr20]) (show 0≤(k:ℝ) by positivity)]
  have hM : 0<M := ringQuarter_pos r hk
  have Mr : r≤M := by
    unfold M ringQuarter
    have T := Nat.mul_le_mul_left (2*r+1) (show 1≤k from hk)
    omega
  have Hsup (a : ℤ) (ha : a∈K) : Int.natAbs (a-j)≤M :=
    (Finset.le_sup (f:=fun i=>Int.natAbs (i-j)) ha).trans (hN.trans Mr)
  have HK (a : ℤ) (ha : a∈K) : l≤a-(M:ℤ)+1 ∧ a+(M:ℤ)≤l+4*(M:ℤ) := by
    have T := Hsup a ha
    dsimp [l]
    omega
  have Hinside : K⊆cyclicSites (4*(M:ℤ)) l := by
    intro a ha
    have T := Hsup a ha
    apply mem_cyclicSites.mpr
    dsimp [l]
    omega
  have PrepRadius : (r:ℝ)/20≤((r/10:ℕ):ℝ) := by
    apply (div_le_iff₀ (show (0:ℝ)<20 by norm_num)).mpr
    have R : 20≤r := by exact_mod_cast hr20
    exact_mod_cast (show r≤(r/10)*20 by omega)
  have PrepInitial : G₀≤((r/10:ℕ):ℝ) := by
    have E : G₀≤(r:ℝ)/20 := by
      dsimp [R₀] at hR
      nlinarith only [hR,hL₀.le,(Nat.cast_nonneg N : (0:ℝ)≤N)]
    exact E.trans PrepRadius
  have radius_time : 2*(M:ℝ)≤b*t/8 := by
    have W' := mul_le_mul_of_nonneg_right W₂ (show (0:ℝ)≤r by positivity)
    have Z := mul_le_mul_of_nonneg_left Rtimes hb.le
    nlinarith only [W',Z,Mup]
  have SeedDist : |(u:ℝ)-(j:ℝ)|≤b*t/4 := by
    have E : t/B=b*t/4 := by dsimp [B]; field_simp
    rwa [E] at hdist
  have prep (v : Fin k×Bool) :
      actualLineHealthyBall q s x (u₀ v) (r/10)≤G*Real.exp (-g*((r/10:ℕ):ℝ)) := by
    have V : |(u₀ v:ℝ)-(j:ℝ)|≤2*(M:ℝ) := chart_center_distance j r k hk v
    have D₁ : |(u:ℝ)-(u₀ v:ℝ)|≤b*s := by
      have Z := abs_sub_le (u:ℝ) (j:ℝ) (u₀ v:ℝ)
      rw [abs_sub_comm (j:ℝ) (u₀ v:ℝ)] at Z
      have G := mul_le_mul_of_nonneg_left half hb.le
      dsimp [s]
      nlinarith only [Z,SeedDist,V,radius_time,G,mul_nonneg hb.le ht0.le]
    simpa only [Nat.floor_natCast] using Hprep (r/10:ℕ) PrepInitial s hs (u₀ v) x ⟨u,hu,D₁⟩
  obtain ⟨Hcap,Hexp⟩ := Hscale r hr1
  have mix (y : Layout) (H : ∀ v, ¬ballHealthy (u₀ v) (r/10) y) :
      |lineLimit q δ f y-finiteBernCylinderMean q K f|≤‖f‖*(D*Real.exp (-d*r)) := by
    have W := Hgood r k hk l δ hRclip hδ Hcap K f hF y HK Hinside H
    exact W.trans (mul_le_mul_of_nonneg_left Hexp (norm_nonneg f))
  have F := actual_line_final_seed_assembly hq.le hQ.le hs hδ
    (show 0≤‖f‖*(D*Real.exp (-d*r)) by positivity)
    u₀ (r/10) f x (finiteBernCylinderMean_abs hq.le hQ.le K f) mix
  rw [hsδ] at F
  have prep_exp : Real.exp (-g*((r/10:ℕ):ℝ))≤Real.exp (-c'*r) := by
    apply Real.exp_le_exp.mpr
    have Z := mul_le_mul_of_nonpos_left PrepRadius (neg_nonpos.mpr hg.le)
    have H := mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right d (g/20))) (show (0:ℝ)≤r by positivity)
    linarith only [Z,H]
  have S : (∑ b : Fin k×Bool,actualLineHealthyBall q s x (u₀ b) (r/10))≤
      (2*(k:ℝ))*G*Real.exp (-c'*r) := by
    have W := Finset.sum_le_sum (s:=Finset.univ) (fun b _=>
      (prep b).trans (mul_le_mul_of_nonneg_left prep_exp hG.le))
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_left_comm (k:ℝ) 2] using W
  have E₁ : Real.exp (-d*(r:ℝ))≤Real.exp (-c'*r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left d (g/20)))
      (show (0:ℝ)≤r by positivity))
  have E₂ : Real.exp (-c'*(r:ℝ))≤Real.exp (-(c'/(2*W))*t) := by
    apply Real.exp_le_exp.mpr
    have J := mul_le_mul_of_nonpos_left hrD (neg_nonpos.mpr hc'.le)
    exact J.trans_eq (by ring)
  refine F.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left E₁ hD.le) (norm_nonneg f))
    (mul_le_mul_of_nonneg_left S (show 0≤2*‖f‖ by positivity))).trans ?_)
  refine (show ‖f‖*(D*Real.exp (-c'*r))+2*‖f‖*(2*(k:ℝ)*G*Real.exp (-c'*r)) =
      D'*‖f‖*Real.exp (-c'*r) by dsimp [D']; ring).le.trans ?_
  exact mul_le_mul_of_nonneg_left E₂ (by dsimp [D']; positivity)

#print axioms actual_FA1f_local_equilibrium_all_densities
end FA1FLine
