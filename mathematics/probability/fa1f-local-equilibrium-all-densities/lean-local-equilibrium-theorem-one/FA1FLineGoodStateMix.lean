import FA1FLineFinalAssembly
import FA1FActualRingMixing
open Filter
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine

def restrictToCyclic (m l : ℤ) (x : Layout) : CyclicLayout m l := fun i=>x i.val

lemma restrictToCyclic_chart {m l : ℤ} (hm : 0<m) (x : Layout) {j : ℤ} (hj : j∈cyclicSites m l) :
    cyclicLift m l hm (restrictToCyclic m l x) j=x j :=
  congrArg (restrictToCyclic m l x) (cyclicRep_of_mem hm ⟨j,hj⟩)

def blockCenterFamily (l : ℤ) (r : ℕ) {k : ℕ} (b : Fin k×Bool) : ℤ :=
  if b.2 then firstBlockCenter l r b.1 else secondBlockCenter l r b.1

lemma cyclic_sites_card_nat {m l : ℤ} (hm : 0≤m) : (cyclicSites m l).card=m.toNat := by
  simp [cyclicSites,Int.card_Ico]

private lemma equal_blocks_nonempty (l : ℤ) (r k : ℕ) (b : Fin k) :
    (equalRingBlock l r b).Nonempty := Finset.card_pos.mp (by
      rw [actual_ring_block_card]
      unfold blockWidth
      positivity)

set_option maxHeartbeats 1000000 in
/-- On a truly seeded final-time chart, compare the actual line with
the conditioned clipped chain and remove the conditioning. Every error
is kept with its actual finite normalization. -/
theorem actual_line_final_good_state_estimate {q : ℝ} (hq : 0<q) (hQ : q<1)
    (bg : NamedFlatBlockGap q) (compare : NamedFiniteEntropyVariance)
    (tensor : NamedFiniteTensorization) (spec : NamedFiniteSpectralGross) :
    ∃ e c C L₀ γ : ℝ, 0<e ∧ 0<c ∧ 0<C ∧ 0<L₀ ∧ 0<γ ∧
    ∀ (r k : ℕ) (hk : 0<k) (l : ℤ) (δ : ℝ), L₀≤(r:ℝ)→0≤δ→
      (r:ℝ)+(e/denseSeedTime)*δ≤ringQuarter r k →
      ∀ (K : Finset ℤ) (f : LayoutObs) (hF : DependsOn f K) (x : Layout),
      let M := ringQuarter r k
      let hM : 0<4*(M:ℤ) := by exact_mod_cast (show 0<4*ringQuarter r k by
        have := ringQuarter_pos r hk; positivity)
      let w := blockWidth r
      let α := (4+2*((w:ℝ)*(-Real.log (min q (1-q)))))/γ
      (∀ j∈K, l≤j-(M:ℤ)+1 ∧ j+(M:ℤ)≤l+4*(M:ℤ)) →
      K⊆cyclicSites (4*(M:ℤ)) l →
      (∀ b : Fin k×Bool,¬ballHealthy (blockCenterFamily l r b) (r/10) x) →
      |lineLimit q δ f x-finiteBernCylinderMean q K f|≤ ‖f‖*
        (4*(K.card:ℝ)*δ^M/(M.factorial:ℝ) +
          (16*(M:ℝ))*δ*(k:ℝ)*(C*Real.exp (-c*r)) +
          2*Real.exp (-γ*δ/2+4*(M:ℝ)*(-Real.log (min q (1-q)))*Real.exp (-2*δ/α)) +
          2*(k:ℝ)*(1-q)^w) := by
  obtain ⟨e,c,C,L₀,he,hc,hC,hL₀,Hclip⟩ := actual_equal_ring_blocks_clipping_bound hq hQ
  obtain ⟨γ,hγ,Hmix⟩ := actual_ring_clipped_exponential_mixing_profile hq hQ bg compare tensor spec
  refine ⟨e,c,C,L₀,γ,he,hc,hC,hL₀,hγ,?_⟩
  intro r k hk l δ hR hδ hcap K f hF x
  dsimp only
  intro HK HK' Hseed
  let M := ringQuarter r k
  let m : ℤ := 4*(M:ℤ)
  have hM := ringQuarter_pos r hk
  have hm : 1<m := by dsimp [m]; omega
  have hpos : 0<m := (by norm_num : (0:ℤ)<1).trans hm
  let z := restrictToCyclic m l x
  let F : FiniteObs (CyclicLayout m l) := fun y=>f (cyclicLift m l hpos y)
  let S := allBlocksNonempty (equalRingBlock l r : Fin k→_)
  let U : ProposalRule ↥(cyclicSites m l) (CyclicLayout m l) :=
    fun i b=>clipUpdate S (cyclicFiniteRefresh hpos i b)
  let P := proposalP q δ (cyclicFiniteRefresh hpos) F z
  let Q := proposalP q δ U F z
  let G := finMean (conditionedBernWeight q S) F
  have fNorm : ‖F‖≤‖f‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr
    intro y
    exact f.norm_coe_le_norm _
  have Card : (Fintype.card (cyclicSites m l):ℝ)=4*(M:ℝ) := by
    have N : Fintype.card (cyclicSites m l)=4*M := by
      simpa [m] using cyclic_sites_card_nat (l:=l) (m:=m) hpos.le
    exact_mod_cast N
  have seeds (b : Fin k) (t : Bool) :
      ∃ u : ℤ, cyclicLift m l hpos z u=true ∧
        |(u:ℝ)-(blockCenterFamily l r (b,t):ℝ)|≤(r:ℝ)/10 := by
    let j := blockCenterFamily l r (b,t)
    have B : ¬ballHealthy j (r/10) x := Hseed (b,t)
    unfold ballHealthy at B
    push_neg at B
    obtain ⟨u,hu,hx⟩ := B
    have Hball : u∈ballSites j r :=
      (mem_ballSites _ _ _).mpr (hu.trans (Nat.div_le_self _ _))
    have Hblock : ballInBlock hpos (equalRingBlock l r b) j r := by
      dsimp [j,blockCenterFamily]
      cases t
      · exact (equal_blocks_actual_ball_geometry l r hpos b).2.1
      · exact (equal_blocks_actual_ball_geometry l r hpos b).1
    have W : ((Int.natAbs (u-j)):ℝ)≤(r:ℝ)/10 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<10)).mpr
      exact_mod_cast (show Int.natAbs (u-j)*10≤r from
        (Nat.mul_le_mul_right 10 hu).trans (Nat.div_mul_le_self _ _))
    exact ⟨u,(restrictToCyclic_chart hpos x (Hblock u Hball).1).trans
      (Bool.eq_true_of_not_eq_false hx),by simpa [←Int.cast_sub,Int.natCast_natAbs] using W⟩
  have good : S z := by
    intro b
    obtain ⟨u,hv,hd⟩ := seeds b true
    change |(u:ℝ)-(firstBlockCenter l r b:ℝ)|≤(r:ℝ)/10 at hd
    have H : u∈ballSites (firstBlockCenter l r b) r := by
      apply (mem_ballSites _ _ _).mpr
      have W : ((Int.natAbs (u-firstBlockCenter l r b)):ℝ)≤r := by
        have Z : |(u:ℝ)-(firstBlockCenter l r b:ℝ)|≤r :=
          hd.trans (by nlinarith only [(Nat.cast_nonneg r : (0:ℝ)≤r)])
        simpa [←Int.cast_sub,Int.natCast_natAbs] using Z
      exact_mod_cast W
    exact ⟨cyclicRep m l hpos u,((equal_blocks_actual_ball_geometry l r hpos b).1 u H).2,hv⟩
  have LineRing : |lineLimit q δ f x-P| ≤ ‖f‖*(4*(K.card:ℝ)*δ^M/(M.factorial:ℝ)) := by
    have W := actual_ring_line_comparison hpos hq.le hQ.le hδ z x f K hF M
      (fun j hj=>(HK j hj).1) (fun j hj=>(HK j hj).2)
      (fun j hj i hi₁ hi₂=>restrictToCyclic_chart hpos x (mem_cyclicSites.mpr
        ⟨by have := (HK j hj).1; omega,by have := (HK j hj).2; omega⟩))
    rw [←actual_cyclic_P_apply hpos,←actual_ring_proposal_semigroup_exact hpos,
      ←lineLimit_eq_actualLineCylinder hq.le hQ.le hδ,abs_sub_comm] at W
    convert W using 1
    ring
  have Clipping : |P-Q|≤‖f‖*((16*(M:ℝ))*δ*(k:ℝ)*(C*Real.exp (-c*r))) := by
    have W := Hclip r k hk l δ hR hδ hcap z F (fun b=>⟨seeds b true,seeds b false⟩)
    rw [Card,abs_sub_comm] at W
    exact W.trans ((mul_le_mul_of_nonneg_right fNorm
      (show 0≤(16*(M:ℝ))*δ*(k:ℝ)*(C*Real.exp (-c*r)) by positivity)).trans_eq' (by ring))
  let α := (4+2*((blockWidth r:ℝ)*(-Real.log (min q (1-q)))))/γ
  have Mixing : |Q-G|≤‖f‖*(2*Real.exp (-γ*δ/2+4*(M:ℝ)*(-Real.log (min q (1-q)))*
      Real.exp (-2*δ/α))) := by
    have W := Hmix l r k hm δ hδ z F good
    unfold ringMassLog at W
    rw [Card] at W
    change |Q-G|≤2*‖F‖*Real.exp (-γ*δ/2+4*(M:ℝ)*(-Real.log (min q (1-q)))*
      Real.exp (-2*δ/α)) at W
    have WP := mul_le_mul_of_nonneg_left fNorm (show (0:ℝ)≤2 by norm_num)
    exact W.trans ((mul_le_mul_of_nonneg_right WP (Real.exp_nonneg _)).trans_eq (by ring))
  have Condition : |G-finiteBernCylinderMean q K f|≤‖f‖*(2*(k:ℝ)*(1-q)^blockWidth r) := by
    have W := actual_bern_nonempty_blocks_TV hq hQ (equalRingBlock l r : Fin k→_)
      (equal_blocks_nonempty l r k) F
    simp only [actual_ring_block_card,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at W
    have V := actual_product_ring_cylinder_mean hpos q K HK' f hF
    change (∑ y,bernWeight q y*F y)=_ at V
    rw [V] at W
    have hQn : 0≤1-q := sub_nonneg.mpr hQ.le
    have WP := mul_le_mul_of_nonneg_left fNorm (show (0:ℝ)≤2 by norm_num)
    exact W.trans ((mul_le_mul_of_nonneg_right WP (show 0≤(k:ℝ)*(1-q)^blockWidth r by positivity)).trans_eq (by ring))
  have T₁ := abs_sub_le (lineLimit q δ f x) P (finiteBernCylinderMean q K f)
  have T₂ := abs_sub_le P Q (finiteBernCylinderMean q K f)
  have T₃ := abs_sub_le Q G (finiteBernCylinderMean q K f)
  refine (T₁.trans (add_le_add LineRing (T₂.trans (add_le_add Clipping
    (T₃.trans (add_le_add Mixing Condition)))))).trans_eq ?_
  change _ = ‖f‖*(4*(K.card:ℝ)*δ^M/(M.factorial:ℝ) +
    (16*(M:ℝ))*δ*(k:ℝ)*(C*Real.exp (-c*r)) +
    2*Real.exp (-γ*δ/2+4*(M:ℝ)*(-Real.log (min q (1-q)))*Real.exp (-2*δ/α)) +
    2*(k:ℝ)*(1-q)^blockWidth r)
  ring

#print axioms actual_line_final_good_state_estimate
end FA1FLine
