import KlingerRayCurrent

noncomputable section
open Set
open scoped BigOperators ENNReal NNReal
namespace PushyBethe

theorem layerWords_child_partition (D n : ℕ) :
    layerWords D (n+1)=(layerWords D n).biUnion (childAddress D) := by
  ext w
  constructor
  · intro hw
    obtain ⟨hl,hb⟩:=layerWords_mem.mp hw
    let a := w.take n
    have hn : n<w.length := by omega
    have ha : a∈layerWords D n := layerWords_mem.mpr ⟨List.length_take_of_le (by omega),fun j hj=>hb j (List.mem_of_mem_take hj)⟩
    refine Finset.mem_biUnion.mpr ⟨a,ha,childAddress_mem.mpr ⟨w[n],hb _ (List.getElem_mem _),?_⟩⟩
    have he:=List.take_succ_eq_append_getElem hn
    rw [←hl,List.take_length] at he
    exact he
  · intro hw
    obtain ⟨a,ha,hwa⟩:=Finset.mem_biUnion.mp hw
    obtain ⟨j,hj,rfl⟩:=childAddress_mem.mp hwa
    obtain ⟨hl,hb⟩:=layerWords_mem.mp ha
    exact layerWords_mem.mpr ⟨by simp [hl],by intro i hi; rcases List.mem_append.mp hi with hi|hi; exact hb i hi; simpa using List.mem_singleton.mp hi ▸ hj⟩

theorem child_disjoint_of_same_length (D : ℕ) {a x : Address} (h : a.length=x.length) (hn : a≠x) :
    Disjoint (childAddress D a) (childAddress D x) := by
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  have ha := addressPrefix_take (childAddress_prefix hw)
  have hx := addressPrefix_take (childAddress_prefix hw')
  rw [h,hx] at ha
  exact hn ha.symm

theorem abstractRayCurrent_level_sum (D : ℕ) (ω : Address→Bool) (q : ℝ≥0) (hq : q≤1)
    (h : 0<thinningMass D q hq ω) (n : ℕ) :
    (∑ a∈layerWords D n,abstractRayCurrent D ω q hq a)=1 := by
  induction n with
  | zero => simpa [layerWords] using abstractRayCurrent_root D ω q hq h
  | succ n ih =>
    rw [layerWords_child_partition,Finset.sum_biUnion]
    · simp_rw [abstractRayCurrent_conserve]
      exact ih
    · intro a ha x hx hne
      exact child_disjoint_of_same_length D ((layerWords_mem.mp ha).1.trans (layerWords_mem.mp hx).1.symm) hne

theorem abstractRayCurrent_level_energy (D : ℕ) (ω : Address→Bool) (q : ℝ≥0) (hq : q≤1)
    (h : 0<thinningMass D q hq ω) (n : ℕ) :
    (∑ a∈layerWords D n,(abstractRayCurrent D ω q hq a)^2)≤(q:ℝ)^n/(thinningMass D q hq ω).toReal := by
  calc
    _≤∑ a∈layerWords D n,((q:ℝ)^n/(thinningMass D q hq ω).toReal)*abstractRayCurrent D ω q hq a := by
      apply Finset.sum_le_sum
      intro a ha
      have hh := abstractRayCurrent_bound D ω q hq a
      rw [(layerWords_mem.mp ha).1] at hh
      simpa only [sq] using mul_le_mul_of_nonneg_right hh (abstractRayCurrent_nonneg D ω q hq a)
    _=((q:ℝ)^n/(thinningMass D q hq ω).toReal)*(∑ a∈layerWords D n,abstractRayCurrent D ω q hq a) := by
      rw [Finset.mul_sum]
    _=_ := by rw [abstractRayCurrent_level_sum D ω q hq h n,mul_one]

theorem abstractRayCurrent_summable (D : ℕ) (ω : Address→Bool) (q : ℝ≥0) (hq : q≤1)
    (hq' : q<1) (h : 0<thinningMass D q hq ω) :
    Summable (fun a : Address=>(abstractRayCurrent D ω q hq a)^2) := by
  classical
  let α := (thinningMass D q hq ω).toReal
  have hgeo : Summable (fun n : ℕ=>(q:ℝ)^n/α) :=
    (summable_geometric_of_lt_one q.coe_nonneg (by exact_mod_cast hq')).div_const α
  apply summable_of_sum_le (c:=∑' n : ℕ,(q:ℝ)^n/α) (fun _=>sq_nonneg _)
  intro F
  let G := F.filter (fun a=>∀ j∈a,j<D)
  let N := F.sup List.length
  have hsum : (∑ a∈F,(abstractRayCurrent D ω q hq a)^2)=
      ∑ a∈G,(abstractRayCurrent D ω q hq a)^2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hn
    have hn' : ¬∀ j∈a,j<D := fun h=>hn (Finset.mem_filter.mpr ⟨ha,h⟩)
    rw [abstractRayCurrent_zero D ω q hq a (fun h=>hn' h.1)]
    simp
  have hsub : G⊆(Finset.range (N+1)).biUnion (layerWords D) := by
    intro a ha
    obtain ⟨ha,hb⟩:=Finset.mem_filter.mp ha
    have hl : a.length≤N := Finset.le_sup (f:=List.length) ha
    exact Finset.mem_biUnion.mpr ⟨a.length,Finset.mem_range.mpr (by omega),layerWords_mem.mpr ⟨rfl,hb⟩⟩
  rw [hsum]
  calc
    _≤∑ a∈(Finset.range (N+1)).biUnion (layerWords D),(abstractRayCurrent D ω q hq a)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>sq_nonneg _)
    _=∑ n∈Finset.range (N+1),∑ a∈layerWords D n,(abstractRayCurrent D ω q hq a)^2 := by
      apply Finset.sum_biUnion
      intro a ha b hb hne
      exact Finset.disjoint_left.mpr (fun x hx hy=>hne ((layerWords_mem.mp hx).1.symm.trans (layerWords_mem.mp hy).1))
    _≤∑ n∈Finset.range (N+1),(q:ℝ)^n/α :=
      Finset.sum_le_sum (fun n _=>abstractRayCurrent_level_energy D ω q hq h n)
    _≤_ := hgeo.sum_le_tsum _ (fun _ _=>by dsimp [α]; positivity)

#print axioms abstractRayCurrent_level_sum
#print axioms abstractRayCurrent_summable
end PushyBethe
