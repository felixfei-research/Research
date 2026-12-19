import QMCCompactCrossing
open Set Filter
open scoped Topology
namespace QMCFinite
noncomputable section

def orbitPatch {X G : Type*} [TopologicalSpace X] (A : G→X→X) (u : X→ℝ) (p : X) :=
  {x | ∃ g y, JoinedIn (minus u) p y ∧ A g y=x}

def ExactlyTwo {X : Type*} [TopologicalSpace X] (u : X→ℝ) :=
  (minus u).Nonempty ∧ (plus u).Nonempty ∧
  ∀ x∈nonnode u, connectedComponentIn (nonnode u) x = if u x<0 then minus u else plus u

def ExactlyFour (u : Config→ℝ) (φ : Spin→ℝ) :=
  Function.Injective (fun a : Bool×Bool => oldLabel φ a.1 a.2) ∧
  (∀ a : Bool×Bool, ∃ x∈nonnode u, connectedComponentIn (nonnode u) x=oldLabel φ a.1 a.2) ∧
  (∀ x∈nonnode u, ∃ a : Bool×Bool, connectedComponentIn (nonnode u) x=oldLabel φ a.1 a.2)

lemma block_paths_of_cut {V : Type*} [AddCommGroup V] [Module ℝ V] {ev : V→ₗ[ℝ] (Spin→ℝ)}
    (H : FormGround ev) (φ : Spin→ℝ) (hφ : ev H.ground=φ) (hC : Continuous φ)
    (hSwap : ∀ z, φ (swapBlock z)= -φ z)
    (p : Spin) (hp : φ p<0)
    (hCut : CutForm H (orbitPatch spinAct φ p)) :
    ∀ a, IsPathConnected (labelSet φ a) := by
  have hm : p∈orbitPatch spinAct φ p := ⟨false,p,JoinedIn.refl hp,rfl⟩
  have he : ev H.ground p≠0 := hφ.symm ▸ ne_of_lt hp
  have hcover := cut_covers H hCut hm he
  rw [hφ] at hcover
  have hs (g : Bool) (z : Spin) : φ (spinAct g z) = if g then -φ z else φ z := by cases g <;> simp [spinAct,hSwap]
  obtain ⟨hn,hp'⟩ := finite_sign_orbit_completion hC spinAct spinAct_continuous id hs p hp true rfl block_involution
    (fun g hg => by cases g; exact JoinedIn.refl hp; cases hg) hcover
  intro a
  cases a
  · exact hn
  · exact hp'

lemma old_state_exact_four {φ : Spin→ℝ} (hC : Continuous φ)
    (h : ∀ a, IsPathConnected (labelSet φ a)) : ExactlyFour (oldWave φ) φ := by
  have eh (a b : Bool) {z : Spin} (h₁ : z∈labelSet φ a) (h₂ : z∈labelSet φ b) : a=b := by
    cases a <;> cases b
    · rfl
    · exfalso; exact (not_lt_of_ge (show 0<φ z from h₂).le h₁)
    · exfalso; exact (not_lt_of_ge (show 0<φ z from h₁).le h₂)
    · rfl
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    obtain ⟨x,hx,_⟩ := oldLabel_paths h a b
    change oldLabel φ a b=oldLabel φ c d at he
    have hy : x∈oldLabel φ c d := he ▸ hx
    exact Prod.ext (eh a c hx.1 hy.1) (eh b d hx.2 hy.2)
  · rintro ⟨a,b⟩
    obtain ⟨x,hx,_⟩ := oldLabel_paths h a b
    exact ⟨x,oldLabel_nonnode a b hx,old_label_is_component hC h hx⟩
  · intro x hx
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hx) with ha|ha <;>
      rcases lt_or_gt_of_ne (right_ne_zero_of_mul hx) with hb|hb
    · exact ⟨(false,false),old_label_is_component hC h ⟨ha,hb⟩⟩
    · exact ⟨(false,true),old_label_is_component hC h ⟨ha,hb⟩⟩
    · exact ⟨(true,false),old_label_is_component hC h ⟨ha,hb⟩⟩
    · exact ⟨(true,true),old_label_is_component hC h ⟨ha,hb⟩⟩

theorem exact_component_transfer {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ev : V→ₗ[ℝ] (Config→ℝ)) (H : ℝ→FormGround ev)
    (φ : Spin→ℝ) (hφ : Continuous φ) (hBlk : ∀ a, IsPathConnected (labelSet φ a))
    (hSwap : ∀ z, φ (swapBlock z)= -φ z)
    (hbase : ev (H 0).ground = oldWave φ)
    (Ω : Set Config) (hEven : ∀ x∈Ω, spinPairAct (true,true) x∈Ω)
    (hAvoid : ∀ a b {x y}, x∈Ω → y∈Ω → JoinedIn (oldLabel φ a b) x y →
      JoinedIn (Ω∩oldLabel φ a b) x y)
    (hCont : ∀ g, Continuous (ev (H g).ground))
    (hPairAct : ∀ g b x, ev (H g).ground (spinPairAct b x) =
      if spinOdd b then -ev (H g).ground x else ev (H g).ground x)
    (hCut : ∀ g x, ev (H g).ground x<0 → Nonempty
      (CutForm (H g) (orbitPatch spinPairAct (ev (H g).ground) x)))
    (h0 : CompactConvergence Ω (fun g => ev (H g).ground) (oldWave φ))
    {x y : Config} (hx : x∈Ω) (hy : y∈Ω) (hX : x∈oldLabel φ true false)
    (hY : y∈oldLabel φ false true)
    (hBridge : ∀ᶠ g : ℝ in 𝓝[>] 0, JoinedIn (minus (ev (H g).ground)) x y) :
    ExactlyFour (ev (H 0).ground) φ ∧
      ∃ g₀>0, ∀ g∈Ioo 0 g₀, ExactlyTwo (ev (H g).ground) := by
  refine ⟨hbase.symm ▸ old_state_exact_four hφ hBlk,?_⟩
  have hNeg : oldLabel φ false true ⊆ minus (oldWave φ) := by
    intro z hz
    change oldWave φ z<0
    exact mul_neg_of_neg_of_pos (show φ z.1<0 from hz.1) (show 0<φ z.2 from hz.2)
  have hSwapX : spinPairAct (true,true) x∈oldLabel φ false true := by
    change φ (swapBlock x.1)<0 ∧ 0<φ (swapBlock x.2)
    rw [hSwap,hSwap]
    exact ⟨neg_lt_zero.mpr hX.1, neg_pos.mpr hX.2⟩
  have hJ := hAvoid false true hy (hEven x hx)
    ((oldLabel_paths hBlk false true).joinedIn y hY (spinPairAct (true,true) x) hSwapX)
  have hJ' : JoinedIn (Ω ∩ minus (oldWave φ)) y (spinPairAct (true,true) x) :=
    hJ.mono (fun _ hz => ⟨hz.1,hNeg hz.2⟩)
  have hPath := path_under_compact_convergence Ω (fun g => ev (H g).ground) (oldWave φ)
    ((hφ.comp continuous_fst).mul (hφ.comp continuous_snd)) h0 hJ'
  have hFin : ∀ᶠ g : ℝ in 𝓝[>] 0, ExactlyTwo (ev (H g).ground) := by
    filter_upwards [hBridge,hPath] with g hB hP
    let U := ev (H g).ground
    have hp : U x<0 := hB.mem.1
    have horb (b : Bool×Bool) (hb : spinOdd b=false) :
        JoinedIn (minus U) x (spinPairAct b x) := by
      obtain ⟨a,c⟩ := b
      cases a <;> cases c
      · exact JoinedIn.refl hp
      · cases hb
      · cases hb
      · exact hB.trans hP
    obtain ⟨cut⟩ := hCut g x hp
    have hv : x∈orbitPatch spinPairAct U x := ⟨(false,false),x,JoinedIn.refl hp,rfl⟩
    have hc := cut_covers (H g) cut hv (ne_of_lt hp)
    obtain ⟨hn,hp'⟩ := finite_sign_orbit_completion (hCont g) spinPairAct pairAct_continuous spinOdd
      (hPairAct g) x hp (true,false) rfl (pairAct_involution _) horb hc
    exact ⟨hn.isConnected.nonempty,hp'.isConnected.nonempty,two_components_of_sign_paths (hCont g) hn hp'⟩
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp hFin
end
end QMCFinite
