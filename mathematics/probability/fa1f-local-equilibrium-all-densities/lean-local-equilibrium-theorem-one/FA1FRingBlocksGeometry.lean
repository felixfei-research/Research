import FA1FRingBlockControl
open scoped BigOperators
noncomputable section
namespace FA1FLine

def blockWidth (r : ℕ) : ℕ := 8*r+4

def ringQuarter (r k : ℕ) : ℕ := (2*r+1)*k

def blockStart (l : ℤ) (r : ℕ) {k : ℕ} (b : Fin k) : ℤ :=
  l+(b.val:ℤ)*(blockWidth r:ℤ)

def equalRingBlock (l : ℤ) (r : ℕ) {k : ℕ} (b : Fin k) :
    Finset (cyclicSites (4*(ringQuarter r k:ℤ)) l : Type) :=
  Finset.univ.filter (fun i=>blockStart l r b ≤ i.val ∧ i.val < blockStart l r b+(blockWidth r:ℤ))

def firstBlockCenter (l : ℤ) (r : ℕ) {k : ℕ} (b : Fin k) : ℤ :=
  blockStart l r b+r

def secondBlockCenter (l : ℤ) (r : ℕ) {k : ℕ} (b : Fin k) : ℤ :=
  blockStart l r b+3*r+1

lemma ringQuarter_pos (r : ℕ) {k : ℕ} (hk : 0<k) : 0<ringQuarter r k := by unfold ringQuarter; positivity

private lemma blockStart_bounds (l : ℤ) (r : ℕ) {k : ℕ} (b : Fin k) :
    l≤blockStart l r b ∧ blockStart l r b+(blockWidth r:ℤ)≤l+4*(ringQuarter r k:ℤ) := by
  constructor
  · unfold blockStart
    linarith only [mul_nonneg (show (0:ℤ)≤b.val by positivity) (show (0:ℤ)≤blockWidth r by positivity)]
  · have A : (b.val:ℤ)+1≤k := by exact_mod_cast (show b.val+1≤k from b.isLt)
    have B := mul_le_mul_of_nonneg_right A (show (0:ℤ)≤blockWidth r by positivity)
    unfold blockStart blockWidth ringQuarter at *
    push_cast at *
    nlinarith only [B]

theorem equal_blocks_actual_ball_geometry (l : ℤ) (r : ℕ) {k : ℕ}
    (hm : 0<4*(ringQuarter r k:ℤ)) (b : Fin k) :
    ballInBlock hm (equalRingBlock l r b) (firstBlockCenter l r b) r ∧
    ballInBlock hm (equalRingBlock l r b) (secondBlockCenter l r b) r ∧
    Disjoint (ballSites (firstBlockCenter l r b) r) (ballSites (secondBlockCenter l r b) r) := by
  have H : ∀ i : ℤ, blockStart l r b ≤ i → i < blockStart l r b+(blockWidth r:ℤ) →
      i∈cyclicSites (4*(ringQuarter r k:ℤ)) l ∧ cyclicRep _ l hm i∈equalRingBlock l r b := by
    intro i h₁ h₂
    obtain ⟨S,T⟩ := blockStart_bounds l r b
    have E : i∈cyclicSites (4*(ringQuarter r k:ℤ)) l := mem_cyclicSites.mpr ⟨S.trans h₁,h₂.trans_le T⟩
    refine ⟨E,?_⟩
    rw [show cyclicRep _ l hm i=(⟨i,E⟩ : (cyclicSites (4*(ringQuarter r k:ℤ)) l : Type))
      from cyclicRep_of_mem hm ⟨i,E⟩]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,h₂⟩
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨A,B⟩ := Finset.mem_Icc.mp hi
    dsimp [firstBlockCenter] at A B
    apply H i <;> simp [blockWidth] at * <;> omega
  · intro i hi
    obtain ⟨A,B⟩ := Finset.mem_Icc.mp hi
    dsimp [secondBlockCenter] at A B
    apply H i <;> simp [blockWidth] at * <;> omega
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have HU := (Finset.mem_Icc.mp hi).2
    have HV := (Finset.mem_Icc.mp hj).1
    dsimp [firstBlockCenter,secondBlockCenter] at HU HV
    omega

instance {m l : ℤ} (hm : Fact (0<m)) : Nonempty (cyclicSites m l) :=
  ⟨⟨l,mem_cyclicSites.mpr ⟨le_rfl,by have := hm.out; omega⟩⟩⟩

theorem actual_equal_ring_blocks_clipping_bound {q : ℝ} (hq : 0<q) (hQ : q<1) :
    ∃ e c C L₀ : ℝ, 0<e ∧ 0<c ∧ 0<C ∧ 0<L₀ ∧
      ∀ (r k : ℕ) (hk : 0<k) (l : ℤ) (t : ℝ), L₀≤(r:ℝ) → 0≤t →
      (r:ℝ)+(e/denseSeedTime)*t≤ringQuarter r k →
      let M := ringQuarter r k
      let hm : 0<4*(M:ℤ) := by exact_mod_cast (show 0<4*ringQuarter r k by
        have := ringQuarter_pos r hk; positivity)
      ∀ (x : CyclicLayout (4*(M:ℤ)) l) (f : FiniteObs (CyclicLayout (4*(M:ℤ)) l)),
      (∀ b : Fin k,
        (∃ u : ℤ, cyclicLift (4*(M:ℤ)) l hm x u=true ∧
          |(u:ℝ)-(firstBlockCenter l r b:ℝ)|≤(r:ℝ)/10) ∧
        (∃ u : ℤ, cyclicLift (4*(M:ℤ)) l hm x u=true ∧
          |(u:ℝ)-(secondBlockCenter l r b:ℝ)|≤(r:ℝ)/10)) →
      |proposalP q t (fun i b=>clipUpdate (allBlocksNonempty (equalRingBlock l r : Fin k→_))
          (cyclicFiniteRefresh hm i b)) f x - proposalP q t (cyclicFiniteRefresh hm) f x| ≤
          2*(Fintype.card (cyclicSites (4*(M:ℤ)) l):ℝ)*‖f‖*t*((k:ℝ)*(2*(C*Real.exp (-c*r)))) := by
  obtain ⟨e,c,C,L₀,he,hc,hC,hL₀,H⟩ := actual_ring_healthy_gap_all_times hq hQ
  refine ⟨e,c,C,L₀,he,hc,hC,hL₀,?_⟩
  intro r k hk l t hR ht hcap
  dsimp only
  intro x f Hseed
  let M := ringQuarter r k
  have hM := ringQuarter_pos r hk
  have hm : 0<4*(M:ℤ) := by exact_mod_cast (show 0<4*M by positivity)
  have K := actual_ring_restriction_TV_from_two_balls hm hq.le hQ.le ht
    (show 0≤C*Real.exp (-c*r) by positivity) (equalRingBlock l r : Fin k→_)
    (firstBlockCenter l r) (secondBlockCenter l r) r
    (fun b=>(equal_blocks_actual_ball_geometry l r hm b).1)
    (fun b=>(equal_blocks_actual_ball_geometry l r hm b).2.1)
    (fun b=>(equal_blocks_actual_ball_geometry l r hm b).2.2) x f
  simp only [Fintype.card_fin] at K
  apply K
  intro s hs b
  have hsCap := (add_le_add_left (mul_le_mul_of_nonneg_left hs.2 (div_nonneg he.le denseSeedTime_pos.le)) (r:ℝ)).trans hcap
  constructor
  · simpa only [Nat.floor_natCast] using H M hM l r s hR hs.1 hsCap _ x (Hseed b).1
  · simpa only [Nat.floor_natCast] using H M hM l r s hR hs.1 hsCap _ x (Hseed b).2

#print axioms actual_equal_ring_blocks_clipping_bound
end FA1FLine
