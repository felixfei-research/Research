import MakWiredWindowLimit
import Mathlib.Probability.StrongLaw

open Filter Finset
open scoped Topology
namespace MakWindow
open WiredTransfer (Network)

abbrev PWVertex := List ℕ
abbrev PWEdge := PWVertex × ℕ

def pwHead (e : PWEdge) : PWVertex := e.1
def pwTail (e : PWEdge) : PWVertex := e.2 :: e.1
def pwCost (gaps : PWVertex → ℕ → ℝ) (e : PWEdge) : ℝ :=
  ∑ j∈range (e.2+1), gaps e.1 j

theorem pwit_connected (x y : PWVertex) :
    Relation.ReflTransGen (fun a b => ∃ e : PWEdge,
      (pwHead e=a ∧ pwTail e=b) ∨ (pwTail e=a ∧ pwHead e=b)) x y := by
  let R := fun a b => ∃ e : PWEdge,
    (pwHead e=a ∧ pwTail e=b) ∨ (pwTail e=a ∧ pwHead e=b)
  have h (x : PWVertex) : Relation.ReflTransGen R x [] ∧ Relation.ReflTransGen R [] x := by
    induction x with
    | nil => exact ⟨.refl,.refl⟩
    | cons i u ih =>
      exact ⟨(Relation.ReflTransGen.single (⟨(u,i),Or.inr ⟨rfl,rfl⟩⟩ : R (i::u) u)).trans ih.1,
        ih.2.tail ⟨(u,i),Or.inl ⟨rfl,rfl⟩⟩⟩
  exact (h x).1.trans (h y).2

theorem pw_tail_injective : Function.Injective pwTail := by
  intro a b h
  obtain ⟨h₁,h₂⟩ := List.cons.inj h
  exact Prod.ext h₂ h₁

theorem pw_incident_summable (c : PWEdge → ℝ) (hc : ∀ e,0≤c e)
    (hChildren : ∀ v, Summable (fun k => c (v,k))) (v : PWVertex) :
    Summable (fun e => if pwHead e=v ∨ pwTail e=v then c e else 0) := by
  classical
  let f := fun e : PWEdge => if e.1=v then c e else 0
  let g := fun e : PWEdge => if pwTail e=v then c e else 0
  have hF : Summable f := by
    have hh := (summable_extend_zero (g := fun k : ℕ => (v,k))
      (fun _ _ h => congrArg Prod.snd h)).mpr (hChildren v)
    apply hh.congr
    intro e
    by_cases h : e.1=v
    · rcases e with ⟨a,k⟩
      change a=v at h
      subst a
      simpa [f] using (Function.Injective.extend_apply (f := fun k : ℕ => (v,k)) (fun _ _ hg => congrArg Prod.snd hg)
        (fun k => c (v,k)) 0 k)
    · rw [Function.extend_apply' _ _ _]
      · exact (if_neg h).symm
      · rintro ⟨k,hk⟩
        exact h ((congrArg Prod.fst hk).symm)
  have hG : Summable g := by
    apply summable_of_finite_support
    apply (Set.finite_singleton v).preimage pw_tail_injective.injOn |>.subset
    intro e he
    by_contra hh
    exact he (if_neg hh)
  refine Summable.of_nonneg_of_le (fun e => by split_ifs <;> simp [hc])
    (fun e => ?_) (hF.add hG)
  change (if pwHead e=v ∨ pwTail e=v then c e else 0) ≤ f e+g e
  unfold f g pwHead
  split_ifs <;> simp_all [hc] <;> exact le_add_self

noncomputable def pwNetwork (gaps : PWVertex→ℕ→ℝ) (b : ℝ)
    (hChildren : ∀ v, Summable (fun k => Real.exp (-b*pwCost gaps (v,k)))) :
    Network PWVertex PWEdge :=
  { head := pwHead
    tail := pwTail
    conductance := fun e => Real.exp (-b*pwCost gaps e)
    positive := fun _ => Real.exp_pos _
    incidentSummable := pw_incident_summable _ (fun _ => (Real.exp_pos _).le) hChildren }

theorem pw_cost_exp_summable (gaps : PWVertex→ℕ→ℝ) (b : ℝ) (hb : 0<b)
    (v : PWVertex)
    (hLLN : Tendsto (fun n : ℕ => (∑ i ∈ range n, gaps v i) / n) atTop (𝓝 1)) :
    Summable (fun k => Real.exp (-b*pwCost gaps (v,k))) := by
  have h := hLLN.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1))
  have h' := (tendsto_add_atTop_nat 1).eventually h
  have hsum : Summable (fun k : ℕ => Real.exp (-(b/2))^k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_norm_bounded_eventually_nat hsum ?_
  filter_upwards [h'] with k hk
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hn : (0:ℝ)<(k+1:ℕ) := Nat.cast_pos.mpr (Nat.zero_lt_succ _)
  have hh := (lt_div_iff₀ hn).mp hk
  have hv : (k:ℝ)/2 ≤ pwCost gaps (v,k) := by
    unfold pwCost
    push_cast at hh
    linarith
  nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hv)]

end MakWindow
