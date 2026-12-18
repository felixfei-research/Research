import OrbifoldAlternating
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Alternating

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Equiv Equiv.Perm Finset
namespace OrbifoldBad

abbrev PTorsion (n p : ℕ) := { g : Perm (Fin n) // g^p=1 }
abbrev CycleClass (n p k : ℕ) :=
  { g : Perm (Fin n) // g.cycleType = Multiset.replicate k p }

theorem prime_torsion_type (n p : ℕ) (hp : p.Prime) (g : PTorsion n p) :
    g.val.cycleType = Multiset.replicate g.val.cycleType.card p := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  exact Multiset.eq_replicate.mpr ⟨rfl,pow_prime_eq_one_iff.mp g.property⟩

noncomputable def torsion_equiv_cycles (n p : ℕ) (hp : p.Prime) :
    PTorsion n p ≃ Σ k : Fin (n/p+1), CycleClass n p k := by
  classical
  refine {
    toFun := fun g => ⟨⟨g.val.cycleType.card,?_⟩,⟨g.val,prime_torsion_type n p hp g⟩⟩
    invFun := fun g => ⟨g.2.val,?_⟩
    left_inv := fun g => rfl
    right_inv := ?_ }
  · have hh : g.val.cycleType.card*p ≤ n := by
      have hs := g.val.sum_cycleType
      conv_lhs => rw [← Nat.nsmul_eq_mul,← Multiset.sum_replicate,← prime_torsion_type n p hp g]
      rw [hs]
      exact (Finset.card_le_univ _).trans (by simp)
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp.pos).2 hh)
  · letI : Fact (Nat.Prime p) := ⟨hp⟩
    apply pow_prime_eq_one_iff.mpr
    intro c hc
    rw [g.2.property] at hc
    exact Multiset.eq_of_mem_replicate hc
  · intro g
    have h : (⟨g.2.val.cycleType.card,by
      rw [g.2.property,Multiset.card_replicate]; exact g.1.isLt⟩ : Fin (n/p+1)) = g.1 := by
      apply Fin.ext
      exact congrArg Multiset.card g.2.property |>.trans (Multiset.card_replicate _ _)
    apply Sigma.ext h
    apply (Subtype.heq_iff_coe_eq (fun x => by
      change x.cycleType = Multiset.replicate g.2.val.cycleType.card p ↔ x.cycleType = Multiset.replicate g.1.val p
      rw [g.2.property,Multiset.card_replicate])).mpr
    rfl

theorem exact_cycle_class_cross (n p k : ℕ) (hp : p.Prime) (hk : k*p ≤ n) :
    Fintype.card (CycleClass n p k) *
      ((n-k*p).factorial*p^k*k.factorial) = n.factorial := by
  classical
  have h := card_of_cycleType_mul_eq (Fin n) (Multiset.replicate k p)
  have hgood : (Multiset.replicate k p).sum ≤ Fintype.card (Fin n) ∧
      ∀ a ∈ Multiset.replicate k p, 2 ≤ a := by
    refine ⟨?_,?_⟩
    · simpa [Multiset.sum_replicate,Nat.nsmul_eq_mul] using hk
    · intro a ha
      rw [Multiset.eq_of_mem_replicate ha]
      exact hp.two_le
  rw [if_pos hgood,Fintype.card_fin,Multiset.sum_replicate,Nat.nsmul_eq_mul,Multiset.prod_replicate] at h
  have hh : (∏ x ∈ (Multiset.replicate k p).toFinset,(Multiset.count x (Multiset.replicate k p)).factorial) = k.factorial := by
    by_cases hzero : k=0
    · subst k; simp
    · have he : (Multiset.replicate k p).toFinset = {p} := by
        ext u
        simp [Multiset.mem_replicate,hzero]
      rw [he,Finset.prod_singleton]
      simp
  rw [hh] at h
  have hcard : ({g | g.cycleType = Multiset.replicate k p} : Finset (Perm (Fin n))).card = Fintype.card (CycleClass n p k) := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (by simp [CycleClass])
  exact hcard ▸ h

theorem torsion_cycle_factorial_bound (n p k : ℕ) (hp : p.Prime) (hk : k*p ≤ n) :
    Fintype.card (CycleClass n p k) * (n/p).factorial ≤ n.factorial * 2^n := by
  have H := exact_cycle_class_cross n p k hp hk
  let s := n-k*p
  have hks : k+s ≤ n := by
    dsimp [s]
    have h := Nat.le_mul_of_pos_left k hp.pos
    rw [mul_comm] at h
    omega
  have hk' : n/p ≤ k+s := by
    apply Nat.div_le_of_le_mul
    have hs : n=k*p+s := by dsimp [s]; omega
    have hle : s≤p*s := Nat.le_mul_of_pos_left s hp.pos
    rw [Nat.mul_add,mul_comm p k]
    omega
  have hh : (k+s).factorial ≤ 2^n*(k.factorial*s.factorial) := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show k≤k+s by omega),
      Nat.add_sub_cancel_left, mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hks))
  calc
    _ ≤ Fintype.card (CycleClass n p k) * (k+s).factorial :=
      Nat.mul_le_mul_left _ (Nat.factorial_le hk')
    _ ≤ Fintype.card (CycleClass n p k) * (2^n*(k.factorial*s.factorial)) := Nat.mul_le_mul_left _ hh
    _ = (Fintype.card (CycleClass n p k) * (s.factorial*k.factorial)) * 2^n := by ring
    _ ≤ (Fintype.card (CycleClass n p k) * (s.factorial*p^k*k.factorial)) * 2^n := by
      gcongr
      have hh := Nat.le_mul_of_pos_left s.factorial (Nat.pow_pos hp.pos (n:=k))
      simpa [mul_comm] using hh
    _ = _ := by rw [show s=n-k*p from rfl,H]

theorem actual_prime_torsion_upper (n p : ℕ) (hp : p.Prime) :
    Fintype.card (PTorsion n p) * (n/p).factorial ≤ (n+1)*2^n*n.factorial := by
  rw [Fintype.card_congr (torsion_equiv_cycles n p hp),Fintype.card_sigma,Finset.sum_mul]
  calc
    _ ≤ ∑ k : Fin (n/p+1), (n.factorial*2^n) := by
      apply Finset.sum_le_sum
      intro k _
      exact torsion_cycle_factorial_bound n p k hp ((Nat.le_div_iff_mul_le hp.pos).1 (by have := k.isLt; omega))
    _ = (n/p+1)*(n.factorial*2^n) := by simp
    _ ≤ (n+1)*(n.factorial*2^n) := by gcongr; exact Nat.div_le_self _ _
    _ = _ := by ring

noncomputable def partition_composition {n : ℕ} (p : n.Partition) : Composition n where
  blocks := p.parts.sort (· ≤ ·)
  blocks_pos := fun h => p.parts_pos ((Multiset.mem_sort (r := (· ≤ ·))).mp h)
  blocks_sum := by
    change ((↑(p.parts.sort (· ≤ ·)) : Multiset ℕ).sum)=n
    rw [Multiset.sort_eq,p.parts_sum]

theorem partition_composition_injective (n : ℕ) :
    Function.Injective (@partition_composition n) := by
  intro a b h
  apply Nat.Partition.ext
  have h' := congrArg (fun z : Composition n => (↑z.blocks : Multiset ℕ)) h
  simpa [partition_composition,Multiset.sort_eq] using h'

def classes_partition (n : ℕ) : ConjClasses (Perm (Fin n)) → (Fintype.card (Fin n)).Partition :=
  Quotient.lift (Equiv.Perm.partition) (fun _ _ h => partition_eq_of_isConj.mp h)

theorem classes_partition_injective (n : ℕ) : Function.Injective (classes_partition n) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b h
  exact Quotient.sound (partition_eq_of_isConj.mpr h)

theorem actual_commuting_pair_upper (n : ℕ) :
    Nat.card {w : Perm (Fin n) × Perm (Fin n) // Commute w.1 w.2} ≤ 2^n*n.factorial := by
  rw [card_comm_eq_card_conjClasses_mul_card,Nat.card_eq_fintype_card (α := Perm (Fin n)),Fintype.card_perm,Fintype.card_fin]
  apply Nat.mul_le_mul_right
  have h := Nat.card_le_card_of_injective _ ((partition_composition_injective _).comp (classes_partition_injective n))
  rw [Nat.card_eq_fintype_card (α := Composition (Fintype.card (Fin n))),composition_card,Fintype.card_fin] at h
  exact le_trans h (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

section Conjugation
variable {Γ A : Type*} [Group Γ] [Group A] (B : Subgroup Γ) [B.Normal]
structure Extendible where
  hom : B →* A
  onto : Function.Surjective hom
  preserves : ∀ (x : Γ) (b : B), hom b=1 → hom (MulAut.conjNormal x b)=1

noncomputable def descend (f : Extendible (A:=A) B) (x : Γ) (a : A) : A :=
  f.hom (MulAut.conjNormal x ((f.onto a).choose))

theorem descend_apply_hom (f : Extendible (A:=A) B) (x : Γ) (b : B) :
    descend B f x (f.hom b) = f.hom (MulAut.conjNormal x b) := by
  let a := (f.onto (f.hom b)).choose
  have hh : f.hom a = f.hom b := (f.onto (f.hom b)).choose_spec
  have hk : f.hom (a*b⁻¹)=1 := by rw [map_mul,map_inv,hh,mul_inv_cancel]
  have h := f.preserves x (a*b⁻¹) hk
  rw [map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one] at h
  exact h

noncomputable def descendedAction (f : Extendible (A:=A) B) : Γ →* MulAut A := by
  classical
  have hMul (x : Γ) (a b : A) : descend B f x (a*b)=descend B f x a*descend B f x b := by
    obtain ⟨u,rfl⟩ := f.onto a
    obtain ⟨v,rfl⟩ := f.onto b
    rw [← map_mul, descend_apply_hom, descend_apply_hom, descend_apply_hom, map_mul,map_mul]
  have hComp (x y : Γ) (a : A) : descend B f x (descend B f y a)=descend B f (x*y) a := by
    obtain ⟨u,rfl⟩ := f.onto a
    rw [descend_apply_hom,descend_apply_hom,descend_apply_hom,map_mul]
    rfl
  have hOne (a : A) : descend B f 1 a=a := by
    obtain ⟨u,rfl⟩ := f.onto a
    rw [descend_apply_hom,map_one]
    rfl
  let M : Γ → MulAut A := fun x =>
    { toFun := descend B f x
      invFun := descend B f x⁻¹
      left_inv := fun a => by rw [hComp,inv_mul_cancel,hOne]
      right_inv := fun a => by rw [hComp,mul_inv_cancel,hOne]
      map_mul' := hMul x }
  exact {
    toFun := M
    map_one' := MulEquiv.ext hOne
    map_mul' := fun x y => MulEquiv.ext fun a => (hComp x y a).symm }
theorem descendedAction_eval (f : Extendible (A:=A) B) (b : B) :
    descendedAction B f b.val = MulAut.conj (f.hom b) := by
  ext a
  obtain ⟨z,rfl⟩ := f.onto a
  change descend B f b.val (f.hom z) = _
  rw [descend_apply_hom,MulAut.conjNormal_val]
  simp [MulAut.conj_apply,map_mul,map_inv]

theorem descended_injective (hC : Function.Injective (MulAut.conj : A →* MulAut A)) :
    Function.Injective (descendedAction (A:=A) B) := by
  intro f g he
  have h (b : B) : f.hom b=g.hom b := by
    apply hC
    rw [← descendedAction_eval,← descendedAction_eval,he]
  cases f
  cases g
  congr
  exact MonoidHom.ext h
end Conjugation


section GeneratorCount
variable {Γ : Type*} [Group Γ]

/-- The generator/law data from the empty-mirror, prime-index NEC presentation.
The long relator and the involution condition of mirror generators are not used in the upper bound. -/
structure NECGeneratorData (Γ : Type*) [Group Γ] (a b r p : ℕ) where
  free : Fin a → Γ
  elliptic : Fin r → Γ
  mirror : Fin b → Γ
  link : Fin b → Γ
  order : ∀ i, elliptic i ^ p = 1
  pair : ∀ j, Commute (mirror j) (link j)
  generates : Subgroup.closure (Set.range free ∪ Set.range elliptic ∪
    Set.range mirror ∪ Set.range link)=⊤

theorem actual_nec_hom_finite (n a b r p : ℕ) (P : NECGeneratorData Γ a b r p) : Finite (Γ →* Perm (Fin n)) := by
  classical
  let S := {w : Perm (Fin n) × Perm (Fin n) // Commute w.1 w.2}
  let f : (Γ →* Perm (Fin n)) → ((Fin a → Perm (Fin n)) × ((Fin r → PTorsion n p) × (Fin b → S))) :=
    fun φ => (φ ∘ P.free,(fun i => ⟨φ (P.elliptic i),by rw [← map_pow,P.order,map_one]⟩,
      fun j => ⟨(φ (P.mirror j),φ (P.link j)),(P.pair j).map φ⟩))
  refine Finite.of_injective f ?_
  intro φ ψ hφ
  have H : ∀ x ∈ (Set.range P.free ∪ Set.range P.elliptic ∪ Set.range P.mirror ∪ Set.range P.link),
      φ x=ψ x := by
    intro x hx
    rcases hx with ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)|⟨i,rfl⟩
    · exact congrArg (fun y => y.1 i) hφ
    · exact congrArg (fun y => (y.2.1 i).val) hφ
    · exact congrArg (fun y => (y.2.2 i).val.1) hφ
    · exact congrArg (fun y => (y.2.2 i).val.2) hφ
  apply MonoidHom.ext
  intro x
  have hx : x ∈ Subgroup.closure (Set.range P.free ∪ Set.range P.elliptic ∪ Set.range P.mirror ∪ Set.range P.link) :=
    P.generates.symm ▸ Subgroup.mem_top x
  exact Subgroup.closure_induction H (by rw [map_one,map_one])
    (fun x y hx hy h₁ h₂ => by rw [map_mul,map_mul,h₁,h₂])
    (fun x hx h₁ => by rw [map_inv,map_inv,h₁]) hx

theorem actual_nec_hom_bound (n a b r p : ℕ) (P : NECGeneratorData Γ a b r p) :
    Nat.card (Γ →* Perm (Fin n)) ≤
      n.factorial^a *
      (Nat.card (PTorsion n p))^r *
      (Nat.card {w : Perm (Fin n) × Perm (Fin n) // Commute w.1 w.2})^b := by
  classical
  let f : (Γ →* Perm (Fin n)) → ((Fin a → Perm (Fin n)) ×
      ((Fin r → PTorsion n p) ×
       (Fin b → {w : Perm (Fin n) × Perm (Fin n) // Commute w.1 w.2}))) :=
      fun φ => (φ ∘ P.free, ⟨fun i => ⟨φ (P.elliptic i),by rw [← map_pow,P.order,map_one]⟩,
        fun j => ⟨⟨φ (P.mirror j),φ (P.link j)⟩,(P.pair j).map φ⟩⟩)
  have hf : Function.Injective f := by
    intro φ ψ h
    have H : ∀ x ∈ (Set.range P.free ∪ Set.range P.elliptic ∪ Set.range P.mirror ∪ Set.range P.link),
        φ x=ψ x := by
      intro x hx
      rcases hx with ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)|⟨i,rfl⟩
      · exact congrArg (fun y => y.1 i) h
      · exact congrArg (fun y => (y.2.1 i).val) h
      · exact congrArg (fun y => (y.2.2 i).val.1) h
      · exact congrArg (fun y => (y.2.2 i).val.2) h
    apply MonoidHom.ext
    intro x
    have hx : x ∈ Subgroup.closure (Set.range P.free ∪ Set.range P.elliptic ∪ Set.range P.mirror ∪ Set.range P.link) :=
      P.generates.symm ▸ Subgroup.mem_top x
    exact Subgroup.closure_induction H (by rw [map_one,map_one])
      (fun x y hx hy h₁ h₂ => by rw [map_mul,map_mul,h₁,h₂])
      (fun x hx h₁ => by rw [map_inv,map_inv,h₁]) hx
  have hh := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fun,
    Nat.card_fin,Nat.card_fin,Nat.card_fin,Nat.card_eq_fintype_card (α:=Perm (Fin n)),
    Fintype.card_perm,Fintype.card_fin] at hh
  simpa [mul_assoc] using hh
end GeneratorCount



section Overgroups
variable {J A : Type*} [Group J] [Group A] (B : Subgroup J) [B.Normal]
def kernelSub (f : B →* A) : Subgroup J := f.ker.map B.subtype

theorem mem_kernelSub_iff (f : B →* A) (b : B) :
    (b.val ∈ kernelSub B f) ↔ f b=1 := by
  rw [kernelSub, Subgroup.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    have h : a=b := Subtype.ext he
    exact h ▸ MonoidHom.mem_ker.mp ha
  · intro h
    exact ⟨b,MonoidHom.mem_ker.mpr h,rfl⟩

theorem base_le_normalizer (f : B →* A) :
    B ≤ (kernelSub B f).normalizer := by
  intro b hb
  apply Subgroup.mem_normalizer_iff.2
  intro z
  constructor
  · intro hz
    obtain ⟨z,hker,rfl⟩ := Subgroup.mem_map.mp hz
    let zb : B := ⟨b,hb⟩
    exact (mem_kernelSub_iff B f (zb*z*zb⁻¹)).2 (by simp [MonoidHom.mem_ker.mp hker])
  · intro hz
    obtain ⟨a,ha,h⟩ := Subgroup.mem_map.mp hz
    let zb : B := ⟨b,hb⟩
    have hh : (zb⁻¹*a*zb : B).val = z := by
      change b⁻¹*a.val*b=z
      change a.val = b*z*b⁻¹ at h
      rw [h]
      simp [mul_assoc]
    rw [← hh]
    exact (mem_kernelSub_iff B f _).2 (by simp [MonoidHom.mem_ker.mp ha])

abbrev PrimeOver [Finite (J ⧸ B)] :=
  { U : Subgroup (J ⧸ B) // (Nat.card U).Prime }

def overPreimage [Finite (J ⧸ B)] (u : PrimeOver B) : Subgroup J :=
  u.val.comap (QuotientGroup.mk' B)

theorem base_le_overPreimage [Finite (J ⧸ B)] (u : PrimeOver B) :
    B ≤ overPreimage B u := by
  intro b hb
  change (QuotientGroup.mk' B) b ∈ u.val
  have h : (QuotientGroup.mk' B) b = 1 := (QuotientGroup.eq_one_iff b).2 hb
  rw [h]
  exact u.val.one_mem

theorem bad_has_prime_overgroup [Finite (J ⧸ B)] (f : B →* A)
    (bad : (kernelSub B f).normalizer ≠ B) :
    ∃ u : PrimeOver B, overPreimage B u ≤ (kernelSub B f).normalizer := by
  let N := (kernelSub B f).normalizer
  let q := QuotientGroup.mk' B
  let W := N.map q
  have hBN : B ≤ N := base_le_normalizer B f
  have hKernel : q.ker = B := QuotientGroup.ker_mk' B
  have hN : W.comap q=N := by
    dsimp [W]
    rw [Subgroup.comap_map_eq,hKernel,sup_of_le_left hBN]
  have hW : W ≠ ⊥ := by
    intro h
    rw [h] at hN
    change q.ker=N at hN
    rw [hKernel] at hN
    exact bad hN.symm
  have hWcard : Nat.card W ≠ 1 := by
    intro hh
    haveI : Nontrivial W := (Subgroup.nontrivial_iff_ne_bot W).mpr hW
    have h2 := Finite.one_lt_card (α:=W)
    omega
  obtain ⟨p,hp,hdvd⟩ := Nat.exists_prime_and_dvd hWcard
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G:=W) p hdvd
  have hxx : orderOf (x.val : J ⧸ B)=p := (Subgroup.orderOf_coe x).trans hx
  let u := Subgroup.zpowers (x.val : J ⧸ B)
  have hu : u ≤ W := by
    rw [Subgroup.zpowers_le]
    exact x.property
  let up : PrimeOver B := ⟨u,by rw [show u = Subgroup.zpowers (x.val : J ⧸ B) from rfl,Nat.card_zpowers,hxx]; exact hp⟩
  refine ⟨up,?_⟩
  change u.comap q ≤ N
  rw [← hN]
  exact Subgroup.comap_mono hu

theorem preserving_iff_subgroup_le_normalizer
    (Λ : Subgroup J) (hB : B≤Λ) (f : B →* A) (hOnto : Function.Surjective f)
    (hNorm : Λ ≤ (kernelSub B f).normalizer) :
    ∃ e : Extendible (A:=A) (B.subgroupOf Λ),
      e.hom = f.comp (Subgroup.subgroupOfEquivOfLe hB).toMonoidHom := by
  let e := Subgroup.subgroupOfEquivOfLe hB
  refine ⟨⟨f.comp e.toMonoidHom, hOnto.comp e.surjective,?_⟩,rfl⟩
  intro x b hb
  have hk : (e b).val ∈ kernelSub B f := (mem_kernelSub_iff B f _).2 hb
  have hk' := (Subgroup.mem_normalizer_iff.mp (hNorm x.property) _).mp hk
  apply (mem_kernelSub_iff B f _).mp
  change x.val*(e b).val*x.val⁻¹ ∈ kernelSub B f
  exact hk'

end Overgroups


section Rate
open Filter
open scoped Topology
theorem log_factorial_elementary (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)*Real.log n-n ≤ Real.log n.factorial ∧
    Real.log n.factorial ≤ (n:ℝ)*Real.log n := by
  have hnp : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt (lt_of_lt_of_le (by decide : (0:ℕ)<1) hn)
  have hπ : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by have := Real.one_le_pi_div_two; linarith)
  refine ⟨?_,?_⟩
  · have h := Stirling.le_log_factorial_stirling (n:=n) (by omega)
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    linarith
  · have h := Real.log_le_log (by positivity : (0:ℝ)<n.factorial) (show (n.factorial:ℝ) ≤ (n:ℝ)^n from by exact_mod_cast Nat.factorial_le_pow n)
    simpa [Real.log_pow] using h

open scoped BigOperators in
theorem log_prime_torsion_rate (p : ℕ) (hp : p.Prime) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (Fintype.card (PTorsion n p) : ℝ) ≤
       (1-(p:ℝ)⁻¹+ε)*Real.log n.factorial := by
  have hP : (0:ℝ) < p := by exact_mod_cast hp.pos
  let C : ℝ := Real.log (2*p)+1
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hC : 0 ≤ C := add_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hi : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
  have hcoeff : 0 ≤ 1-(p:ℝ)⁻¹+ε := by linarith
  have hLog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop,
      (C+3+(1-(p:ℝ)⁻¹+ε))/ε ≤ Real.log n := (tendsto_atTop.1 hLog) _
  filter_upwards [hlarge,eventually_ge_atTop (2*p)] with n hn hn2
  let m := n/p
  have hm1 : 1≤m := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
  have hn1 : 1≤n := by have := hp.two_le; omega
  have hmN : m≤n := Nat.div_le_self _ _
  have hmP : (0:ℝ)<m := by exact_mod_cast Nat.zero_lt_of_lt (lt_of_lt_of_le (by decide : (0:ℕ)<1) hm1)
  have hnP : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt (lt_of_lt_of_le (by decide : (0:ℕ)<1) hn1)
  have hmR : (m:ℝ) ≤ n := by exact_mod_cast hmN
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn1
  have hr := Nat.mod_lt n hp.pos
  have hdiv := Nat.mod_add_div n p
  have hmBound : (n:ℝ)/p-1 ≤ m := by
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hP).2
    have hh : (n:ℝ) = (n%p:ℕ)+(p:ℝ)*(m:ℝ) := by exact_mod_cast hdiv.symm
    have hh' : ((n%p:ℕ):ℝ)<p := by exact_mod_cast hr
    rw [hh,add_mul]
    linarith
  have hmHalf : (n:ℝ)/(2*p) ≤ m := by
    have hnp : (2:ℝ)*p ≤ n := by exact_mod_cast hn2
    have htmp : (2:ℝ) ≤ (n:ℝ)/p := (le_div_iff₀ hP).2 hnp
    rw [show (n:ℝ)/(2*p)=(n:ℝ)/p/2 by ring]
    linarith
  have hlogHalf : Real.log n - Real.log (2*p) ≤ Real.log m := by
    rw [← Real.log_div hnP.ne' (by positivity : (2:ℝ)*p ≠ 0)]
    exact Real.log_le_log (by positivity) hmHalf
  have hLn : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hlogM : (n:ℝ)/p*Real.log n - (C+1)*n ≤ Real.log m.factorial := by
    have h₁ := mul_le_mul_of_nonneg_left hlogHalf hmP.le
    have h₂ := mul_le_mul_of_nonneg_right hmBound hLn
    have h₃ := mul_le_mul_of_nonneg_right hmR hC
    have h₄ := Real.log_le_self hnP.le
    have h₅ := (log_factorial_elementary m hm1).1
    dsimp [C] at h₃ ⊢
    linarith
  let T := (Fintype.card (PTorsion n p):ℝ)
  have hT : 0<T := by
    have : Nonempty (PTorsion n p) := ⟨⟨1,by simp⟩⟩
    dsimp [T]
    positivity
  have hRaw : T*m.factorial ≤ (n+1:ℝ)*2^n*n.factorial := by
    dsimp [T,m]
    exact_mod_cast actual_prime_torsion_upper n p hp
  have hh := Real.log_le_log (show 0<T*m.factorial by positivity) hRaw
  rw [Real.log_mul hT.ne' (by positivity),
     Real.log_mul (by positivity) (by positivity),
     Real.log_mul (by positivity) (by positivity),Real.log_pow] at hh
  have hlogN1 := Real.log_le_sub_one_of_pos (show 0<(n:ℝ)+1 by positivity)
  have hL2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num); linarith
  have hB := mul_le_mul_of_nonneg_left hL2 hnP.le
  have hD := (log_factorial_elementary n hn1).2
  have hDlo := (log_factorial_elementary n hn1).1
  have hx := mul_le_mul_of_nonneg_left hDlo hcoeff
  have hZ : ((n:ℝ)/p)*Real.log n = (p:ℝ)⁻¹*((n:ℝ)*Real.log n) := by rw [div_eq_mul_inv]; ring
  rw [hZ] at hlogM
  have hhn := (div_le_iff₀ he).1 hn
  have hhN := mul_le_mul_of_nonneg_right hhn hnP.le
  dsimp [T] at hh
  dsimp [m] at hlogM
  dsimp [m] at hh
  linarith
end Rate


section UniformRate
open Filter
open scoped Topology
theorem n_log_two_absorbed (ε : ℝ) (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)*Real.log 2 ≤ ε*Real.log n.factorial := by
  have hLog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.1 hLog) (Real.log 2/ε+1),eventually_ge_atTop 1] with n hn h1
  have hh := (log_factorial_elementary n h1).1
  have he' : Real.log 2 ≤ ε*(Real.log n-1) := by
    have := (div_le_iff₀ he).mp (show Real.log 2/ε ≤ Real.log n-1 by linarith)
    linarith
  calc
    _ ≤ (n:ℝ)*(ε*(Real.log n-1)) := mul_le_mul_of_nonneg_left he' (by positivity)
    _ = ε*((n:ℝ)*Real.log n-n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh he.le

theorem fixed_nec_log_hom_bound {Γ : Type*} [Group Γ] (a b r p : ℕ) (hp : p.Prime)
    (P : NECGeneratorData Γ a b r p) (h : ℕ) (hh : 27≤h)
    (area : (a:ℝ)+b-2+r*(1-(p:ℝ)⁻¹) = ((h:ℝ)-2)/p) :
    ∀ᶠ n : ℕ in atTop, Real.log (Nat.card (Γ →* Perm (Fin n)) : ℝ) ≤
      ((h:ℝ)/2+2)*Real.log n.factorial := by
  let ε : ℝ := 1/(2*((r:ℝ)+b+1))
  have he : 0 < ε := by positivity
  have hcoeff : (b:ℝ)*ε+r*ε≤1 := by
    dsimp [ε]
    have hp : 0<2*((r:ℝ)+b+1) := by positivity
    rw [← add_mul,mul_one_div]
    apply (div_le_iff₀ hp).mpr
    linarith [show (0:ℝ)≤r by positivity,show (0:ℝ)≤b by positivity]
  filter_upwards [log_prime_torsion_rate p hp ε he,n_log_two_absorbed ε he] with n hT h2
  have hfin := actual_nec_hom_finite n a b r p P
  let T := (Fintype.card (PTorsion n p):ℝ)
  let W := (Nat.card {w : Perm (Fin n) × Perm (Fin n) // Commute w.1 w.2} : ℝ)
  let q := (n.factorial:ℝ)
  have hq : 0<q := by dsimp [q]; positivity
  have hD : 0 ≤ Real.log q := Real.log_nonneg (by dsimp [q]; exact_mod_cast Nat.factorial_pos n)
  have hTpos : 0<T := by
    have : Nonempty (PTorsion n p) := ⟨⟨1,by simp⟩⟩
    dsimp [T]; positivity
  have hWpos : 0<W := by
    have : Nonempty {w : Perm (Fin n) × Perm (Fin n) // Commute w.1 w.2} := ⟨⟨(1,1),Commute.refl _⟩⟩
    dsimp [W]
    exact_mod_cast Nat.card_pos (α:={w : Perm (Fin n) × Perm (Fin n) // Commute w.1 w.2})
  have hW : Real.log W ≤ (1+ε)*Real.log q := by
    have hr : W ≤ (2:ℝ)^n*q := by dsimp [W,q]; exact_mod_cast actual_commuting_pair_upper n
    have hl := Real.log_le_log hWpos hr
    rw [Real.log_mul (by positivity) hq.ne',Real.log_pow] at hl
    change (n:ℝ)*Real.log 2 ≤ ε*Real.log q at h2
    linarith
  have hf : 0<(Nat.card (Γ →* Perm (Fin n)):ℝ) := by exact_mod_cast Nat.card_pos (α:=Γ →* Perm (Fin n))
  have hcount : (Nat.card (Γ →* Perm (Fin n)):ℝ) ≤ q^a*T^r*W^b := by
    dsimp [q,T,W]
    rw [← Nat.card_eq_fintype_card (α:=PTorsion n p)]
    exact_mod_cast actual_nec_hom_bound n a b r p P
  have hc := Real.log_le_log hf hcount
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow] at hc
  change Real.log T ≤ (1-(p:ℝ)⁻¹+ε)*Real.log q at hT
  have hx := mul_le_mul_of_nonneg_left hT (show (0:ℝ)≤r by positivity)
  have hy := mul_le_mul_of_nonneg_left hW (show (0:ℝ)≤b by positivity)
  have hP : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hH : (2:ℝ)≤h := by exact_mod_cast (by omega : 2≤h)
  have ho : ((h:ℝ)-2)/p ≤ ((h:ℝ)-2)/2 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hP
  have hc' : (a:ℝ)+r*(1-(p:ℝ)⁻¹+ε)+b*(1+ε)≤(h:ℝ)/2+2 := by nlinarith
  have hcc := mul_le_mul_of_nonneg_right hc' hD
  change _ ≤ ((h:ℝ)/2+2)*Real.log q
  nlinarith
end UniformRate


section BadInjection
variable {J : Type*} [Group J] (B : Subgroup J) [B.Normal] [Finite (J ⧸ B)]
abbrev A (n : ℕ) := alternatingGroup (Fin n)
abbrev AllEpi (n : ℕ) := { f : B →* A n // Function.Surjective f }
abbrev BadEpi (n : ℕ) := { f : AllEpi B n // (kernelSub B f.val).normalizer ≠ B }

theorem conj_injective_alt (n : ℕ) (hn : 8≤n) :
    Function.Injective (MulAut.conj : A n →* MulAut (A n)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [Subgroup.eq_bot_iff_forall]
  intro a ha
  have h := MonoidHom.mem_ker.mp ha
  have hc : a ∈ Subgroup.center (A n) := by
    rw [Subgroup.mem_center_iff]
    intro z
    have hh := congrArg (fun f : MulAut (A n) => f z) h
    change a*z*a⁻¹ = z at hh
    calc
      _ = (a*z*a⁻¹)*a := by rw [hh]
      _ = _ := by simp [mul_assoc]
  rw [alternatingGroup.center_eq_bot (α:=Fin n) (by simp; omega)] at hc
  exact hc

noncomputable def indexFor (n : ℕ) (f : BadEpi B n) : PrimeOver B :=
  (bad_has_prime_overgroup B f.val.val f.property).choose

noncomputable def badAction (n : ℕ) (f : BadEpi B n) :
    overPreimage B (indexFor B n f) →* MulAut (A n) := by
  let u := indexFor B n f
  let hn := (bad_has_prime_overgroup B f.val.val f.property).choose_spec
  let e := (preserving_iff_subgroup_le_normalizer B (overPreimage B u)
    (base_le_overPreimage B u) f.val.val f.val.property hn).choose
  exact descendedAction (B.subgroupOf (overPreimage B u)) e

theorem badAction_on_base (n : ℕ) (f : BadEpi B n) (b : B) :
    badAction B n f ⟨b.val,base_le_overPreimage B (indexFor B n f) b.property⟩ =
      MulAut.conj (f.val.val b) := by
  let u := indexFor B n f
  let N := overPreimage B u
  let hb := base_le_overPreimage B u
  let hn := (bad_has_prime_overgroup B f.val.val f.property).choose_spec
  let e := (preserving_iff_subgroup_le_normalizer B N hb f.val.val f.val.property hn).choose
  have he := (preserving_iff_subgroup_le_normalizer B N hb f.val.val f.val.property hn).choose_spec
  let b' : B.subgroupOf N := ⟨⟨b.val,hb b.property⟩,b.property⟩
  change descendedAction (B.subgroupOf N) e b'.val = _
  rw [descendedAction_eval, he]
  rfl

noncomputable def sigmaBadMap (n : ℕ) (autAlt : MulAut (A n) ≃* Perm (Fin n)) :
    BadEpi B n → Σ u : PrimeOver B, (overPreimage B u →* Perm (Fin n)) :=
  fun f => ⟨indexFor B n f,autAlt.toMonoidHom.comp (badAction B n f)⟩

theorem sigmaBadMap_injective (n : ℕ) (hn : 8≤n) (autAlt : MulAut (A n) ≃* Perm (Fin n)) :
    Function.Injective (sigmaBadMap B n autAlt) := by
  intro f g h
  obtain ⟨hix,hact⟩ := Sigma.ext_iff.mp h
  change indexFor B n f = indexFor B n g at hix
  change HEq (autAlt.toMonoidHom.comp (badAction B n f)) (autAlt.toMonoidHom.comp (badAction B n g)) at hact
  apply Subtype.ext
  apply Subtype.ext
  apply MonoidHom.ext
  intro b
  apply conj_injective_alt n hn
  rw [← badAction_on_base B n f b,← badAction_on_base B n g b]
  apply autAlt.injective
  have hgeneral (u v : PrimeOver B) (huv : u=v)
      (F : overPreimage B u →* Perm (Fin n)) (G : overPreimage B v →* Perm (Fin n))
      (he : HEq F G) :
      F ⟨b.val,base_le_overPreimage B u b.property⟩ =
        G ⟨b.val,base_le_overPreimage B v b.property⟩ := by
    subst v
    rw [eq_of_heq he]
  exact hgeneral _ _ hix _ _ hact

end BadInjection


section BadRate
open Filter
open scoped Topology
variable {J : Type*} [Group J] (B : Subgroup J) [B.Normal] [Finite (J ⧸ B)]

noncomputable def epiEquivOfSurface (k n : ℕ) (chart : B ≃* OrbifoldFiveSquare.Surface k) :
    AllEpi B n ≃ OrbifoldFiveSquare.presEpi n k where
  toFun f := ⟨f.val.comp chart.symm.toMonoidHom,f.property.comp chart.symm.surjective⟩
  invFun f := ⟨f.val.comp chart.toMonoidHom,f.property.comp chart.surjective⟩
  left_inv f := by apply Subtype.ext; apply MonoidHom.ext; intro b; simp
  right_inv f := by apply Subtype.ext; apply MonoidHom.ext; intro b; simp

theorem actual_bad_epimorphism_proportion_zero
    (k : ℕ) (hk : 20≤k) (chart : B ≃* OrbifoldFiveSquare.Surface k)
    (classicalAutAlt : ∀ n : ℕ, 8≤n → Nonempty (MulAut (A n) ≃* Perm (Fin n)))
    (necSignatures : ∀ u : PrimeOver B, ∃ a b r : ℕ,
      Nonempty (NECGeneratorData (overPreimage B u) a b r (Nat.card u.val)) ∧
      (a:ℝ)+b-2+r*(1-(Nat.card u.val:ℝ)⁻¹) = ((k+7:ℕ)-2:ℝ)/(Nat.card u.val)) :
    Tendsto (fun n : ℕ => (Nat.card (BadEpi B n) : ℝ) / (Nat.card (AllEpi B n) : ℝ)) atTop (𝓝 0) := by
  classical
  letI : Finite (PrimeOver B) := Finite.of_injective
    (fun u : PrimeOver B => (u.val : Set (J ⧸ B))) (fun u v h => Subtype.ext (SetLike.coe_injective h))
  letI : Fintype (PrimeOver B) := Fintype.ofFinite _
  choose a b r hp harea using necSignatures
  let hData (u : PrimeOver B) := Classical.choice (hp u)
  let K : ℝ := (Fintype.card (PrimeOver B):ℝ) * Real.exp (k*Real.log 2)
  have hK : 0≤K := by dsimp [K]; positivity
  have hBound : ∀ᶠ n : ℕ in atTop, ∀ u : PrimeOver B,
      Real.log (Nat.card (overPreimage B u →* Perm (Fin n)) : ℝ) ≤
      (((k+7:ℕ):ℝ)/2+2)*Real.log n.factorial := by
    apply Filter.eventually_all.mpr
    intro u
    exact fixed_nec_log_hom_bound (a u) (b u) (r u) (Nat.card u.val) u.property (hData u)
      (k+7) (by omega) (harea u)
  have hLog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hD : ∀ᶠ n : ℕ in atTop, (n:ℝ)≤Real.log n.factorial := by
    filter_upwards [(tendsto_atTop.1 hLog) 2,eventually_ge_atTop 1] with n hn h1
    have hh := (log_factorial_elementary n h1).1
    have hh' := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n)
    linarith
  have small : Tendsto (fun n : ℕ => K * Real.exp (-(n:ℝ))) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
    simpa using (tendsto_const_nhds (x:=K)).mul he
  apply squeeze_zero' (Eventually.of_forall (by intro n; positivity)) ?_ small
  filter_upwards [hBound,hD,eventually_ge_atTop 8] with n hU hD hn
  letI (u : PrimeOver B) : Finite (overPreimage B u →* Perm (Fin n)) :=
    actual_nec_hom_finite n _ _ _ _ (hData u)
  let σ := Classical.choice (classicalAutAlt n hn)
  have hInj := Nat.card_le_card_of_injective _ (sigmaBadMap_injective B n hn σ)
  rw [Nat.card_sigma] at hInj
  let q := (n.factorial:ℝ)
  let D := Real.log q
  let c := (((k+7:ℕ):ℝ)/2+2)
  have hUpper (u : PrimeOver B) : (Nat.card (overPreimage B u →* Perm (Fin n)):ℝ) ≤ Real.exp (c*D) := by
    let X := (Nat.card (overPreimage B u →* Perm (Fin n)):ℝ)
    by_cases hz : X=0
    · change X ≤ _
      rw [hz]
      positivity
    · have hpositive : 0<X := lt_of_le_of_ne (by dsimp [X]; positivity) (Ne.symm hz)
      change X ≤ _
      rw [← Real.exp_log hpositive]
      exact Real.exp_le_exp.mpr (hU u)
  have hUp : (Nat.card (BadEpi B n):ℝ) ≤ (Fintype.card (PrimeOver B):ℝ)*Real.exp (c*D) := by
    have hcast : (Nat.card (BadEpi B n):ℝ) ≤ ∑ u : PrimeOver B, (Nat.card (overPreimage B u →* Perm (Fin n)):ℝ) := by
      exact_mod_cast hInj
    apply hcast.trans
    simpa using (Finset.sum_le_sum (fun u _ => hUpper u) :
      (∑ u : PrimeOver B, (Nat.card (overPreimage B u →* Perm (Fin n)):ℝ)) ≤
      ∑ _ : PrimeOver B, Real.exp (c*D))
  have hk' : (20:ℝ)≤k := by exact_mod_cast hk
  have hc : c ≤ (k:ℝ)-1 := by
    dsimp [c]
    push_cast
    linarith
  have hnN : 0≤(n:ℝ) := by positivity
  have hD0 : 0≤D := hnN.trans hD
  have hq : 0<q := by dsimp [q]; positivity
  have hQeq : ((n.factorial/2:ℕ):ℝ)=q/2 := by
    have hh := Nat.div_mul_cancel (Nat.dvd_factorial (show 0<2 by decide) (show 2≤n by omega))
    have hcast : ((n.factorial/2:ℕ):ℝ)*2=q := by dsimp [q]; exact_mod_cast hh
    linarith
  have hEq := Nat.card_congr (epiEquivOfSurface B k n chart)
  have hLow : (q/2)^k ≤ (Nat.card (AllEpi B n):ℝ) := by
    rw [hEq,← hQeq]
    exact_mod_cast OrbifoldFiveSquare.actual_epimorphisms_surface_count n k hn
  have hL : Real.exp ((k:ℝ)*D-k*Real.log 2) = (q/2)^k := by
    rw [← mul_sub,← Real.log_div hq.ne' (by norm_num : (2:ℝ) ≠ 0),← Real.log_pow,Real.exp_log (by positivity)]
  have hCount : (Nat.card (BadEpi B n):ℝ) ≤
      K*Real.exp (-n)*(Nat.card (AllEpi B n):ℝ) := by
    have he := mul_le_mul_of_nonneg_left hLow (show 0≤K*Real.exp (-n) by positivity)
    apply hUp.trans
    apply le_trans _ he
    rw [← hL]
    have hr : K*Real.exp (-n)*Real.exp ((k:ℝ)*D-k*Real.log 2) =
        (Fintype.card (PrimeOver B):ℝ)*Real.exp ((k:ℝ)*D-n) := by
      have he : (k:ℝ)*D-n = (k:ℝ)*Real.log 2+(-n)+((k:ℝ)*D-k*Real.log 2) := by ring
      rw [he,Real.exp_add,Real.exp_add]
      dsimp [K]
      ring
    rw [hr]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have h' := mul_le_mul_of_nonneg_right hc hD0
    linarith
  exact (div_le_iff₀ (lt_of_lt_of_le (by positivity : (0:ℝ)<(q/2)^k) hLow)).mpr hCount
end BadRate

end OrbifoldBad
