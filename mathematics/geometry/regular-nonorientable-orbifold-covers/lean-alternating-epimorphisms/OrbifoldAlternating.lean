import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.Fin.VecNotation

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open Equiv Equiv.Perm
namespace OrbifoldFiveSquare
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem cycle_square_two_swaps (a b c d : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ([a,c,b,d] : List α).formPerm ^ 2 = swap a b * swap c d := by
  ext x
  by_cases ha : x=a
  · subst x
    simp [pow_two,List.formPerm_cons_cons,Equiv.Perm.mul_apply,Equiv.swap_apply_def,
      hab,hac,had,hbc,hbd,hcd,Ne.symm hab,Ne.symm hac,Ne.symm had,Ne.symm hbc,Ne.symm hbd,Ne.symm hcd]
  by_cases hb : x=b
  · subst x
    simp [pow_two,List.formPerm_cons_cons,Equiv.Perm.mul_apply,Equiv.swap_apply_def,
      hab,hac,had,hbc,hbd,hcd,Ne.symm hab,Ne.symm hac,Ne.symm had,Ne.symm hbc,Ne.symm hbd,Ne.symm hcd]
  by_cases hc : x=c
  · subst x
    simp [pow_two,List.formPerm_cons_cons,Equiv.Perm.mul_apply,Equiv.swap_apply_def,
      hab,hac,had,hbc,hbd,hcd,Ne.symm hab,Ne.symm hac,Ne.symm had,Ne.symm hbc,Ne.symm hbd,Ne.symm hcd]
  by_cases hd : x=d
  · subst x
    simp [pow_two,List.formPerm_cons_cons,Equiv.Perm.mul_apply,Equiv.swap_apply_def,
      hab,hac,had,hbc,hbd,hcd,Ne.symm hab,Ne.symm hac,Ne.symm had,Ne.symm hbc,Ne.symm hbd,Ne.symm hcd]
  simp [pow_two,List.formPerm_cons_cons,Equiv.Perm.mul_apply,Equiv.swap_apply_def,ha,hb,hc,hd]

theorem square_odd_order {g : Perm α} (h : Odd (orderOf g)) :
    ∃ r : Perm α, sign r = 1 ∧ r^2=g := by
  obtain ⟨k,hk⟩ := h
  let r := g^(k+1)
  have hg := pow_orderOf_eq_one g
  have hR : r^2 = g := by
    dsimp [r]
    rw [← pow_mul,show (k+1)*2=orderOf g+1 by omega,pow_succ,hg,one_mul]
  have hs : sign g = 1 := by
    have b := congrArg sign hg
    rw [map_pow,map_one,hk,pow_add,pow_mul] at b
    have h2 : sign g ^ 2 = 1 := by rcases Int.units_eq_one_or (sign g) with h|h <;> simp [h]
    rw [h2,one_pow,one_mul,pow_one] at b
    exact b
  exact ⟨r,by simp [r,hs],hR⟩


theorem involution_type {g : Perm α} (hg : g^2 = 1) :
    g.cycleType = Multiset.replicate g.cycleType.card 2 := by
  apply Multiset.eq_replicate.mpr
  refine ⟨rfl,?_⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (pow_prime_eq_one_iff.mp hg)

theorem cycle_four_square_type (g : Perm α) (h : g.IsCycle) (h4 : g.support.card=4) :
    (g^2).cycleType = Multiset.replicate 2 2 := by
  have ho : orderOf g=4 := h.orderOf.trans h4
  have hp : (g^2)^2=1 := by rw [← pow_mul,show (2:ℕ)*2=orderOf g by omega,pow_orderOf_eq_one]
  have ht := involution_type hp
  have hs := (g^2).sum_cycleType
  have hsup : (g^2).support = g.support := h.support_pow_of_pos_of_lt_orderOf (by decide) (by omega)
  rw [hsup,h4] at hs
  have H : (g^2).cycleType.sum = (g^2).cycleType.card*2 := by
    conv_lhs => rw [ht]
    rw [Multiset.sum_replicate,Nat.nsmul_eq_mul]
  rw [ht,show (g^2).cycleType.card = 2 by omega]

theorem pairRootType (g : Perm α)
    (h : ∀ c ∈ g.cycleType, c=4 ∨ c=2) :
    (g^2).cycleType = Multiset.replicate (2 * (g.cycleType.count 4)) 2 := by
  induction g using cycle_induction_on with
  | base_one => simp
  | base_cycles g hg =>
    have hh := h g.support.card (by rw [hg.cycleType]; simp)
    rcases hh with h4|h2
    · rw [cycle_four_square_type g hg h4, hg.cycleType,h4]
      simp
    · have ho := hg.orderOf.trans h2
      rw [← ho,pow_orderOf_eq_one,hg.cycleType,h2]
      simp
  | induction_disjoint g f hgf _ ig inf =>
    rw [hgf.cycleType_mul] at h
    rw [hgf.commute.mul_pow,(hgf.pow_disjoint_pow 2 2).cycleType_mul,hgf.cycleType_mul,
      ig (fun c hc => h c (Multiset.mem_add.mpr (Or.inl hc))),
      inf (fun c hc => h c (Multiset.mem_add.mpr (Or.inr hc))),Multiset.count_add,mul_add,
      Multiset.replicate_add]

theorem square_even_involution_with_two_fixed {g : Perm α} (hgi : g^2=1) (hsg : sign g=1)
    (hspare : g.support.card+2 ≤ Fintype.card α) :
    ∃ r : Perm α, sign r=1 ∧ r^2=g := by
  let m := g.cycleType.card
  have ht : g.cycleType = Multiset.replicate m 2 := involution_type hgi
  have hS : g.support.card = m*2 := by
    rw [← g.sum_cycleType,ht,Multiset.sum_replicate,Nat.nsmul_eq_mul]
  have hEven : Even m := by
    have hpow : (-1 : ℤˣ)^(m*2+m) = 1 := by
      have hh := sign_of_cycleType g
      rw [ht,Multiset.sum_replicate,Nat.nsmul_eq_mul,Multiset.card_replicate,hsg] at hh
      exact hh.symm
    rw [pow_add,show m*2 = 2*m by omega,pow_mul,show (-1:ℤˣ)^2=1 by decide,one_pow,one_mul] at hpow
    by_contra hN
    obtain ⟨k,hk⟩ : Odd m := Nat.not_even_iff_odd.mp hN
    rw [hk,pow_add,pow_mul,show (-1:ℤˣ)^2=1 by decide,one_pow,one_mul,pow_one] at hpow
    exact (by decide : (-1:ℤˣ) ≠ 1) hpow
  obtain ⟨k,hk⟩ := hEven
  let extra := k%2
  let typ := Multiset.replicate k 4 + Multiset.replicate extra 2
  have htyp := (@Equiv.Perm.exists_with_cycleType_iff α _ _ typ).2
  obtain ⟨r,hr⟩ := htyp ⟨by
    simp only [typ,Multiset.sum_add,Multiset.sum_replicate,Nat.nsmul_eq_mul]
    dsimp [extra]
    omega, by
    intro n hn
    change n ∈ Multiset.replicate k 4 + Multiset.replicate extra 2 at hn
    rcases Multiset.mem_add.mp hn with hx|hx
    · have := Multiset.eq_of_mem_replicate hx; omega
    · have := Multiset.eq_of_mem_replicate hx; omega⟩
  have hsq := pairRootType r (by
    intro n hn
    rw [hr] at hn
    change n ∈ Multiset.replicate k 4 + Multiset.replicate extra 2 at hn
    rcases Multiset.mem_add.mp hn with hx|hx
    · exact Or.inl (Multiset.eq_of_mem_replicate hx)
    · exact Or.inr (Multiset.eq_of_mem_replicate hx))
  have htSq : (r^2).cycleType = g.cycleType := by
    rw [hsq,hr,ht]
    have hcount : typ.count 4=k := by simp [typ,show (4:ℕ) ∉ Multiset.replicate extra 2 from fun h => by have := Multiset.eq_of_mem_replicate h; omega]
    rw [hcount,show 2*k=m by omega]
  obtain ⟨u,hu⟩ := isConj_of_cycleType_eq htSq
  have hsr : sign r=1 := by
    rw [sign_of_cycleType,hr]
    have ha : Even (typ.sum+typ.card) := by
      simp only [typ, Multiset.sum_add,Multiset.card_add,Multiset.sum_replicate,Nat.nsmul_eq_mul,
        Multiset.card_replicate]
      exact ⟨(k*5+extra*3)/2,by dsimp [extra]; omega⟩
    obtain ⟨l,hl⟩ := ha
    rw [hl,pow_add,← pow_two]
    exact Int.units_sq _
  let v : Perm α := ↑u
  refine ⟨v*r*v⁻¹,by simp [hsr],?_⟩
  change v*r^2 = g*v at hu
  calc
    _ = v*r^2*v⁻¹ := by simp [pow_two,mul_assoc]
    _ = g := by rw [hu,mul_assoc,mul_inv_cancel,mul_one]


theorem cycle_split_odd_involution (g : Perm α) :
    ∃ u v : Perm α, g=u*v ∧ u^2=1 ∧ Odd (orderOf v) ∧
       u.support ⊆ g.support ∧ v.support ⊆ g.support := by
  induction g using cycle_induction_on with
  | base_one =>
    exact ⟨1,1,by simp,by simp,by simp,by simp,by simp⟩
  | base_cycles g hg =>
    by_cases ho : Odd (orderOf g)
    · exact ⟨1,g,by simp,by simp,ho,by simp,by simp⟩
    · obtain ⟨x,hx,hxCycle⟩ := hg
      let u := swap x (g x)
      let v := u*g
      have hu : u^2=1 := by simp [u,pow_two]
      have he : g=u*v := by rw [show u*v=u^2*g by simp [v,pow_two,mul_assoc],hu,one_mul]
      have hvSup : v.support ⊆ g.support := by
        intro y hy
        exact (mem_support_swap_mul_imp_mem_support_ne hy).1
      have huSup : u.support ⊆ g.support := by
        rw [show u.support = {x,g x} from support_swap hx.symm]
        intro y hy
        simp only [Finset.mem_insert,Finset.mem_singleton] at hy
        rcases hy with rfl|rfl
        · exact mem_support.mpr hx
        · exact mem_support.mpr fun hh => hx (g.injective hh)
      refine ⟨u,v,he,hu,?_,huSup,hvSup⟩
      by_cases hh : g (g x)=x
      · have hg' := (show g.IsCycle from ⟨x,hx,hxCycle⟩).eq_swap_of_apply_apply_eq_self hx hh
        have hv : v=1 := by rw [show v=u*g from rfl,← show u=g from hg'.symm,← pow_two,hu]
        simp [hv]
      · have hh' := (show g.IsCycle from ⟨x,hx,hxCycle⟩).swap_mul hx hh
        rw [hh'.orderOf]
        change Odd v.support.card
        have hD : v.support.card+1 = g.support.card := by
          change (swap x (g x)*g).support.card+1=g.support.card
          rw [support_swap_mul_eq _ _ hh,Finset.sdiff_singleton_eq_erase,
              ← Finset.card_insert_of_notMem (Finset.notMem_erase _ _),Finset.insert_erase (mem_support.mpr hx)]
        have hO : orderOf g = g.support.card := (show g.IsCycle from ⟨x,hx,hxCycle⟩).orderOf
        exact ⟨v.support.card/2,by have := Nat.not_odd_iff_even.mp ho; obtain ⟨k,hk⟩ := this; omega⟩
  | induction_disjoint g f hgf _ ih I =>
    obtain ⟨u,v,huv,hu,hv,hub,hvb⟩ := ih
    obtain ⟨a,b,hab,ha,hb,hab',hbb⟩ := I
    have hua := hgf.mono hub hab'
    have hva := hgf.mono hvb hab'
    have hvb := hgf.mono hvb hbb
    refine ⟨u*a,v*b,?_,?_,?_,?_,?_⟩
    · rw [huv,hab]
      calc
        _ = u*(v*a)*b := by simp [mul_assoc]
        _ = u*(a*v)*b := by rw [hva.commute.eq]
        _ = _ := by simp [mul_assoc]
    · rw [hua.commute.mul_pow,hu,ha,one_mul]
    · rw [hvb.orderOf]
      exact Odd.of_dvd_nat (hv.mul hb) (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
    · intro x hx
      rw [hua.support_mul, Finset.mem_union] at hx
      rw [hgf.support_mul,Finset.mem_union]
      exact hx.imp (hub ·) (hab' ·)
    · intro x hx
      rw [hvb.support_mul, Finset.mem_union] at hx
      rw [hgf.support_mul,Finset.mem_union]
      exact hx.imp (‹v.support ⊆ g.support› ·) (hbb ·)


theorem extract_involution_swap {g : Perm α} (hi : g^2=1) (hne : g ≠ 1) :
    ∃ u v : Perm α, g=u*v ∧ u.IsSwap ∧ Disjoint u v ∧ v^2=1 := by
  have hns : g.cycleFactorsFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun e => hne (cycleFactorsFinset_eq_empty_iff.mp e))
  obtain ⟨u,hm⟩ := hns
  let v := g*u⁻¹
  have hd : Disjoint u v := (disjoint_mul_inv_of_mem_cycleFactorsFinset hm).symm
  have hc := (mem_cycleFactorsFinset_iff.mp hm).1
  have htc : u.cycleType = {2} := by
    rw [hc.cycleType]
    have hh : u.support.card ∈ g.cycleType := Multiset.mem_of_le (cycleType_le_of_mem_cycleFactorsFinset hm)
      (by rw [hc.cycleType]; simp)
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [pow_prime_eq_one_iff.mp hi _ hh]
  have hswap := isSwap_iff_cycleType.mpr htc
  have husq : u^2=1 := by rw [← hswap.orderOf,pow_orderOf_eq_one]
  have hu : v*u=g := by simp [v,mul_assoc]
  have he : g=u*v := by rw [hd.commute.eq,hu]
  have hv : v^2=1 := by
    rw [he,hd.commute.mul_pow,husq,one_mul] at hi
    exact hi
  exact ⟨u,v,he,hswap,hd,hv⟩

theorem actual_swap_sign {u : Perm α} (hu : u.IsSwap) : sign u = -1 := by
  obtain ⟨a,b,h,rfl⟩ := hu
  exact sign_swap h

theorem actual_swap_support {u : Perm α} (hu : u.IsSwap) : u.support.card = 2 := by
  obtain ⟨a,b,h,rfl⟩ := hu
  exact card_support_swap h

theorem even_involution_two_squares (hn : 8 ≤ Fintype.card α) {g : Perm α}
    (hi : g^2=1) (hg : sign g=1) :
    ∃ a b : Perm α, sign a=1 ∧ sign b=1 ∧ a^2*b^2=g := by
  by_cases hs : g.support.card+2 ≤ Fintype.card α
  · obtain ⟨a,ha,he⟩ := square_even_involution_with_two_fixed hi hg hs
    exact ⟨a,1,ha,by simp,by simpa⟩
  · have hng : g ≠ 1 := by intro e; simp [e] at hs; omega
    obtain ⟨u,v,he,hu,hd,hv⟩ := extract_involution_swap hi hng
    have hsv : sign v = -1 := by
      rw [he,map_mul,actual_swap_sign hu,neg_mul,one_mul] at hg
      exact neg_eq_iff_eq_neg.mp hg
    have hnv : v ≠ 1 := by
      intro e
      rw [e,map_one] at hsv
      exact (by decide : (1:ℤˣ) ≠ -1) hsv
    obtain ⟨p,q,hev,hp,hdq,hq⟩ := extract_involution_swap hv hnv
    have hg' : g = (u*p)*q := by rw [he,hev,mul_assoc]
    have hup : Disjoint u p := hd.mono (by rfl) (by rw [hev,hdq.support_mul]; exact Finset.subset_union_left)
    have huq : Disjoint u q := hd.mono (by rfl) (by rw [hev,hdq.support_mul]; exact Finset.subset_union_right)
    have hzq : Disjoint (u*p) q := by
      rw [disjoint_iff_disjoint_support,hup.support_mul,Finset.disjoint_union_left]
      exact ⟨huq.disjoint_support,hdq.disjoint_support⟩
    have hus : u^2=1 := by rw [← hu.orderOf,pow_orderOf_eq_one]
    have hps : p^2=1 := by rw [← hp.orderOf,pow_orderOf_eq_one]
    have hz : (u*p)^2=1 := by rw [hup.commute.mul_pow,hus,hps,one_mul]
    have hsign : sign (u*p)=1 := by simp [actual_swap_sign hu,actual_swap_sign hp]
    have hsq : sign q = 1 := by
      rw [hg',map_mul,hsign,one_mul] at hg
      exact hg
    have hcZ : (u*p).support.card=4 := by
      rw [hup.card_support_mul,actual_swap_support hu,actual_swap_support hp]
    have hcQ : q.support.card+2 ≤ Fintype.card α := by
      have hLe : g.support.card ≤ Fintype.card α :=
        Finset.card_le_univ _
      rw [hg',hzq.card_support_mul,hcZ] at hLe
      omega
    obtain ⟨a,ha,ha'⟩ := square_even_involution_with_two_fixed hz hsign (by omega)
    obtain ⟨b,hb,hb'⟩ := square_even_involution_with_two_fixed hq hsq hcQ
    exact ⟨a,b,ha,hb,by rw [ha',hb',← hg']⟩

theorem alternating_every_element_five_squares (n : ℕ) (hn : 8 ≤ n)
    (g : alternatingGroup (Fin n)) :
    ∃ a b c d e : alternatingGroup (Fin n), a^2*b^2*c^2*d^2*e^2=g := by
  obtain ⟨u,v,he,hu,hv,_,_⟩ := cycle_split_odd_involution (g : Perm (Fin n))
  obtain ⟨r,hr,hrv⟩ := square_odd_order hv
  have hV : sign v=1 := by rw [← hrv,map_pow,hr,one_pow]
  have hU : sign u=1 := by
    have hsg := g.property
    change sign (g : Perm (Fin n))=1 at hsg
    rwa [he,map_mul,hV,mul_one] at hsg
  obtain ⟨a,b,ha,hb,hs⟩ := even_involution_two_squares (by simpa using hn) hu hU
  refine ⟨⟨a,ha⟩,⟨b,hb⟩,⟨r,hr⟩,1,1,?_⟩
  apply Subtype.ext
  change a^2*b^2*r^2*1^2*1^2 = (g:Perm (Fin n))
  rw [hs,hrv,he]
  simp


abbrev Slots (k : ℕ) := Bool ⊕ (Fin k ⊕ Fin 5)

def front (k : ℕ) : List (Slots k) :=
  [Sum.inl false,Sum.inl true] ++ List.ofFn (fun i : Fin k => Sum.inr (Sum.inl i))

def relator (k : ℕ) : FreeGroup (Slots k) :=
  (((front k) ++ List.ofFn (fun i : Fin 5 => Sum.inr (Sum.inr i))).map
    (fun i => FreeGroup.of i ^ 2)).prod

abbrev Surface (k : ℕ) := PresentedGroup ({relator k} : Set (FreeGroup (Slots k)))

def presEpi (n k : ℕ) := {f : Surface k →* alternatingGroup (Fin n) // Function.Surjective f}

noncomputable def values {n k : ℕ} (a b : alternatingGroup (Fin n))
    (x : Fin k → alternatingGroup (Fin n)) (w : Fin 5 → alternatingGroup (Fin n)) :
    Slots k → alternatingGroup (Fin n)
  | Sum.inl false => a
  | Sum.inl true => b
  | Sum.inr (Sum.inl i) => x i
  | Sum.inr (Sum.inr i) => w i

theorem relator_completion (n k : ℕ) (hn : 8 ≤ n) (a b : alternatingGroup (Fin n))
    (x : Fin k → alternatingGroup (Fin n)) : ∃ w : Fin 5 → alternatingGroup (Fin n),
    FreeGroup.lift (values a b x w) (relator k) = 1 := by
  let y := (((front k).map fun i => (values a b x (fun _ => 1) i)^2).prod)
  obtain ⟨a₁,b₁,c₁,d₁,e₁,he⟩ := alternating_every_element_five_squares n hn y⁻¹
  let w : Fin 5 → alternatingGroup (Fin n) := ![a₁,b₁,c₁,d₁,e₁]
  refine ⟨w,?_⟩
  have hFront : ((front k).map fun i => (values a b x w i)^2) =
      ((front k).map fun i => (values a b x (fun _ => 1) i)^2) := by simp [front,values,Function.comp_def]
  rw [relator,map_list_prod]
  simp only [List.map_map,Function.comp_def,map_pow,FreeGroup.lift_apply_of,List.map_append,List.prod_append]
  rw [hFront]
  change y*((List.ofFn fun i : Fin 5 => w i ^ 2).prod) = 1
  have hTail : ((List.ofFn fun i : Fin 5 => w i ^ 2).prod) = y⁻¹ := by
    simpa [w,List.ofFn_succ,mul_assoc] using he
  rw [hTail,mul_inv_cancel]

noncomputable def makeEpi (n k : ℕ) (hn : 8 ≤ n) (a b : alternatingGroup (Fin n))
    (hgen : Subgroup.closure ({a,b} : Set (alternatingGroup (Fin n)))=⊤)
    (x : Fin k → alternatingGroup (Fin n)) : presEpi n k := by
  classical
  let w := (relator_completion n k hn a b x).choose
  have hw := (relator_completion n k hn a b x).choose_spec
  have H : ∀ r ∈ ({relator k} : Set _), FreeGroup.lift (values a b x w) r=1 := by
    intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    exact hw
  let f : Surface k →* alternatingGroup (Fin n) := PresentedGroup.toGroup H
  have hf : ∀ i : Slots k, f (PresentedGroup.of i) = values a b x w i := fun _ => PresentedGroup.toGroup.of H
  refine ⟨f,MonoidHom.range_eq_top.mp ?_⟩
  apply top_unique
  rw [← hgen,Subgroup.closure_le]
  intro v hv
  rcases Set.mem_insert_iff.mp hv with h | h
  · exact ⟨PresentedGroup.of (Sum.inl false), (hf _).trans h.symm⟩
  · have hb := Set.mem_singleton_iff.mp h
    exact ⟨PresentedGroup.of (Sum.inl true), (hf _).trans hb.symm⟩

theorem epimorphisms_surface_count
    (n k : ℕ) (hn : 8 ≤ n) (a b : alternatingGroup (Fin n))
    (hgen : Subgroup.closure ({a,b} : Set (alternatingGroup (Fin n)))=⊤) :
    (n.factorial/2)^k ≤ Nat.card (presEpi n k) := by
  classical
  have hFinite : Finite (presEpi n k) := by
    refine Finite.of_injective (fun f : presEpi n k => fun i : Slots k => f.1 (PresentedGroup.of i)) ?_
    intro f g h
    exact Subtype.ext (PresentedGroup.ext (congrFun h))
  have hInj : Function.Injective (makeEpi n k hn a b hgen) := by
    intro x y h
    funext i
    have he := congrArg (fun f : presEpi n k => f.1 (PresentedGroup.of (Sum.inr (Sum.inl i)))) h
    simpa [makeEpi,values] using he
  have h := Nat.card_le_card_of_injective _ hInj
  have hi : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := alternatingGroup (Fin n)),card_alternatingGroup,Fintype.card_fin] at h
  exact h


def tri (a b c : α) : Perm α := swap a b * swap b c

theorem tri_sign [Fintype α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) :
    sign (tri a b c) = 1 := by simp [tri,sign_swap hab,sign_swap hbc]

theorem tri_apply_first {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    tri a b c a = b := by
  simp [tri,Perm.mul_apply,Equiv.swap_apply_def,hab,hac]
theorem tri_apply_second {a b c : α} (hbc : b ≠ c) (hac : a ≠ c) :
    tri a b c b = c := by
  simp [tri,Perm.mul_apply,Equiv.swap_apply_def,hbc,hac,Ne.symm hac,Ne.symm hbc]
theorem tri_apply_third {a b c : α} (hbc : b ≠ c) :
    tri a b c c = a := by
  simp [tri,Perm.mul_apply,Equiv.swap_apply_def,hbc,Ne.symm hbc]
theorem tri_apply_other {a b c x : α} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    tri a b c x = x := by simp [tri,Perm.mul_apply,Equiv.swap_apply_def,ha,hb,hc]

theorem tri_inverse_first {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (tri a b c)⁻¹ = tri b a c := by
  ext x
  apply (tri a b c).injective
  rw [apply_inv_self]
  by_cases h₁ : x=a
  · subst x
    rw [tri_apply_second hac hbc,tri_apply_third hbc]
  by_cases h₂ : x=b
  · subst x
    rw [tri_apply_first hab.symm hbc,tri_apply_first hab hac]
  by_cases h₃ : x=c
  · subst x
    rw [tri_apply_third hac,tri_apply_second hbc hac]
  rw [tri_apply_other h₂ h₁ h₃,tri_apply_other h₁ h₂ h₃]

theorem conjugate_tri (p : Perm α) (a b c : α) :
    p*tri a b c*p⁻¹ = tri (p a) (p b) (p c) := by
  rw [tri,tri,show p*(swap a b*swap b c)*p⁻¹ =
      (p*swap a b*p⁻¹)*(p*swap b c*p⁻¹) by simp [mul_assoc]]
  have h (x y : α) : p*swap x y*p⁻¹ = swap (p x) (p y) :=
    Equiv.symm_trans_swap_trans x y p
  rw [h,h]


theorem tri_rotate {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tri a b c = tri b c a := by
  ext x
  by_cases ha : x=a
  · subst x; rw [tri_apply_first hab hac,tri_apply_third hac.symm]
  by_cases hb : x=b
  · subst x; rw [tri_apply_second hbc hac,tri_apply_first hbc hab.symm]
  by_cases hc : x=c
  · subst x; rw [tri_apply_third hbc,tri_apply_second hac.symm hab.symm]
  rw [tri_apply_other ha hb hc,tri_apply_other hb hc ha]

theorem tri_reverse {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (tri a b c)⁻¹ = tri a c b := by
  rw [tri_inverse_first hab hac hbc,tri_rotate hab.symm hbc hac]

theorem cross_tri_mul {p a b c : α}
    (hpa : p≠a) (hpb : p≠b) (hpc : p≠c) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    tri p a b * tri p b c = tri a b c := by
  ext x
  rw [Perm.mul_apply]
  by_cases hp : x=p
  · subst x
    rw [tri_apply_first hpb hpc,tri_apply_third hab,tri_apply_other hpa hpb hpc]
  by_cases ha : x=a
  · subst x
    rw [tri_apply_other hpa.symm hab hac,tri_apply_second hab hpb,tri_apply_first hab hac]
  by_cases hb : x=b
  · subst x
    rw [tri_apply_second hbc hpc,tri_apply_other hpc.symm hac.symm hbc.symm,tri_apply_second hbc hac]
  by_cases hc : x=c
  · subst x
    rw [tri_apply_third hbc,tri_apply_first hpa hpb,tri_apply_third hbc]
  rw [tri_apply_other hp hb hc,tri_apply_other hp ha hb,tri_apply_other ha hb hc]

theorem anchor_step {H : Subgroup (Perm α)} {p a b c : α}
    (hpa : p≠a) (hpb : p≠b) (hpc : p≠c) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (h1 : tri p a b ∈ H) (h2 : tri p b c ∈ H) : tri p a c ∈ H := by
  have h := H.mul_mem (H.mul_mem h1 h2) (H.inv_mem h1)
  rw [conjugate_tri,tri_apply_first hpa hpb,tri_apply_third hab,tri_apply_other hpc.symm hac.symm hbc.symm] at h
  rw [← tri_inverse_first hpa hpc hac] at h
  exact H.inv_mem_iff.mp h

theorem anchor_from_consecutive {H : Subgroup (Perm α)} {p a b c : α}
    (hpa : p≠a) (hpb : p≠b) (hpc : p≠c) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (h1 : tri p a b ∈ H) (h2 : tri a b c ∈ H) : tri p b c ∈ H := by
  have h := H.mul_mem (H.mul_mem h1 h2) (H.inv_mem h1)
  rw [conjugate_tri,tri_apply_second hab hpb,tri_apply_third hab,tri_apply_other hpc.symm hac.symm hbc.symm] at h
  rw [← tri_inverse_first hpb hpc hbc] at h
  exact H.inv_mem_iff.mp h


theorem tri_three_cycle {a b c : α} (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    (tri a b c).IsThreeCycle := by
  rw [← card_support_eq_three_iff,tri,support_swap_mul_swap]
  · simp [hab,hac,hbc]
  · simp [hab,hac,hbc]

theorem subgroup_has_all_alternating_of_anchors (H : Subgroup (Perm α)) (p : α)
    (Hanchors : ∀ a b, p≠a → p≠b → a≠b → tri p a b ∈ H) :
    alternatingGroup α ≤ H := by
  rw [← closure_three_cycles_eq_alternating,Subgroup.closure_le]
  intro g hg
  change g.IsThreeCycle at hg
  obtain ⟨x,hx⟩ := hg.isCycle
  have hLen : (toList g x).length=3 := by
    rw [length_toList,(show g.IsCycle from hg.isCycle).cycleOf_eq hx.1,hg.card_support]
  obtain ⟨a,b,c,habc⟩ := List.length_eq_three.mp hLen
  have hnodup : ([a,b,c] : List α).Nodup := habc ▸ nodup_toList g x
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or,List.nodup_singleton,and_true] at hnodup
  simp only [List.not_mem_nil,not_false_eq_true,and_true,List.nodup_nil] at hnodup
  obtain ⟨⟨hab,hac⟩,hbc⟩ := hnodup
  have hh := formPerm_toList g x
  rw [habc,hg.isCycle.cycleOf_eq hx.1] at hh
  have he : g=tri a b c := by simpa [tri,List.formPerm_cons_cons] using hh.symm
  rw [he]
  by_cases hpa : p=a
  · subst a; exact Hanchors _ _ hab hac hbc
  by_cases hpb : p=b
  · subst b
    rw [tri_rotate hab hac hbc]
    exact Hanchors _ _ hbc (Ne.symm hab) (Ne.symm hac)
  by_cases hpc : p=c
  · subst c
    rw [tri_rotate hab hac hbc,tri_rotate hbc (Ne.symm hab) (Ne.symm hac)]
    exact Hanchors _ _ (Ne.symm hac) (Ne.symm hbc) hab
  rw [← cross_tri_mul hpa hpb hpc hab hac hbc]
  exact H.mul_mem (Hanchors _ _ hpa hpb hab) (Hanchors _ _ hpb hpc hbc)

theorem closure_pair_top_of_body (p q : alternatingGroup α)
    (h : alternatingGroup α ≤ Subgroup.closure ({(p:Perm α),(q:Perm α)} : Set (Perm α))) :
    Subgroup.closure ({p,q} : Set (alternatingGroup α))=⊤ := by
  let f := (alternatingGroup α).subtype
  let K := Subgroup.closure ({p,q} : Set (alternatingGroup α))
  have hm : K.map f = Subgroup.closure ({(p:Perm α),(q:Perm α)} : Set (Perm α)) := by
    rw [show K=Subgroup.closure ({p,q} : Set (alternatingGroup α)) from rfl,MonoidHom.map_closure]
    congr 1
    simp [f,Set.image_insert_eq]
  apply top_unique
  intro u _
  have hu := h u.property
  rw [← hm] at hu
  obtain ⟨v,hv,hvu⟩ := Subgroup.mem_map.mp hu
  have : v=u := Subtype.ext hvu
  exact this ▸ hv

theorem all_anchors_indexed_chain {N m : ℕ} (hm : 2 ≤ m)
    (p : Fin N) (H : Subgroup (Perm (Fin N)))
    (j : Fin m → Fin N) (hj : Function.Injective j)
    (hAvoid : ∀ i, p≠j i) (hCover : ∀ a ≠ p, ∃ i, j i=a)
    (hEdges : ∀ k : ℕ, ∀ hk : k+1<m,
      tri p (j ⟨k,by omega⟩) (j ⟨k+1,hk⟩) ∈ H) :
    alternatingGroup (Fin N) ≤ H := by
  have hIncreasing (a b : Fin m) (hab : a.val < b.val) : tri p (j a) (j b) ∈ H := by
    obtain ⟨b,hb⟩ := b
    induction b using Nat.strong_induction_on generalizing a with
    | h b ih =>
      change a.val < b at hab
      by_cases h : a.val+1=b
      · have hh := hEdges a.val (by omega)
        have he : (⟨a.val+1,by omega⟩ : Fin m) = ⟨b,hb⟩ := Fin.ext h
        rw [he] at hh
        exact hh
      · let c : Fin m := ⟨b-1,by omega⟩
        have hca : a.val<c.val := by dsimp [c]; omega
        have hcb : c.val<b := by dsimp [c]; omega
        have h1 := ih c.val hcb a c.isLt hca
        have h2 := hEdges c.val (by omega)
        have he : (⟨c.val+1,by omega⟩ : Fin m) = ⟨b,hb⟩ := Fin.ext (by change b-1+1=b; omega)
        rw [he] at h2
        exact anchor_step (hAvoid _) (hAvoid _) (hAvoid _)
          (fun e => (ne_of_lt hca) (congrArg Fin.val (hj e)))
          (fun e => (ne_of_lt hab) (congrArg Fin.val (hj e)))
          (fun e => (ne_of_lt hcb) (congrArg Fin.val (hj e))) h1 h2
  apply subgroup_has_all_alternating_of_anchors H p
  intro x y hx hy hxy
  obtain ⟨a,rfl⟩ := hCover x hx.symm
  obtain ⟨b,rfl⟩ := hCover y hy.symm
  rcases lt_or_gt_of_ne (show a.val≠b.val from fun he => hxy (congrArg j (Fin.ext he))) with h|h
  · exact hIncreasing a b h
  · have hh := H.inv_mem (hIncreasing b a h)
    rw [tri_reverse hy hx hxy.symm] at hh
    exact hh


theorem alternating_two_generated_odd (n : ℕ) (hn : 8 ≤ n) (ho : Odd n) :
    ∃ a b : alternatingGroup (Fin n), Subgroup.closure ({a,b} : Set (alternatingGroup (Fin n)))=⊤ := by
  letI : NeZero n := ⟨by omega⟩
  let p : Fin n := ⟨0,by omega⟩
  let v₁ : Fin n := ⟨1,by omega⟩
  let v₂ : Fin n := ⟨2,by omega⟩
  let ℓ : Fin n := ⟨n-1,by omega⟩
  let r := Fin.cycleRange ℓ
  let g := tri p v₁ v₂
  let H : Subgroup (Perm (Fin n)) := Subgroup.closure ({r,g} : Set (Perm (Fin n)))
  have hr : r ∈ H := Subgroup.subset_closure (by simp)
  have hg : g ∈ H := Subgroup.subset_closure (by simp)
  have hsr : sign r=1 := by
    change sign (Fin.cycleRange ℓ)=1
    rw [Fin.sign_cycleRange]
    obtain ⟨k,hk⟩ := ho
    change (-1:ℤˣ)^(n-1)=1
    rw [show n-1=2*k by omega,pow_mul]
    simp
  have hsg : sign g=1 := tri_sign (by intro h; have := congrArg Fin.val h; simp [p,v₁] at this) (by intro h; have := congrArg Fin.val h; simp [v₁,v₂] at this)
  have step (k : ℕ) (hk : k+1<n) : r ⟨k,by omega⟩ = ⟨k+1,hk⟩ := by
    apply Fin.ext
    exact Fin.coe_cycleRange_of_lt (show (⟨k,by omega⟩ : Fin n)<ℓ from by change k<n-1; omega)
  have triples (k : ℕ) (hk : k+2<n) :
      tri (⟨k,by omega⟩ : Fin n) ⟨k+1,by omega⟩ ⟨k+2,hk⟩ ∈ H := by
    induction k with
    | zero => exact hg
    | succ k ih =>
      have h := H.mul_mem (H.mul_mem hr (ih (by omega))) (H.inv_mem hr)
      rw [conjugate_tri,step k (by omega),step (k+1) (by omega),step (k+2) (by omega)] at h
      exact h
  let j : Fin (n-1) → Fin n := fun a => ⟨a.val+1,by have := a.isLt; omega⟩
  have hj : Function.Injective j := by intro a b h; apply Fin.ext; have hh := congrArg Fin.val h; change a.val+1=b.val+1 at hh; omega
  have hj₀ (i) : p≠j i := by intro h; have hh := congrArg Fin.val h; change 0=i.val+1 at hh; omega
  have hc (a : Fin n) (ha : a ≠ p) : ∃ i, j i = a := by
    have hA : a.val ≠ 0 := fun h => ha (Fin.ext h)
    exact ⟨⟨a.val-1,by have := a.isLt; omega⟩,Fin.ext (by change a.val-1+1=a.val; omega)⟩
  have edges (k : ℕ) (hk : k+1<n-1) :
      tri p (j ⟨k,by omega⟩) (j ⟨k+1,hk⟩) ∈ H := by
    induction k with
    | zero => exact hg
    | succ k ih =>
      let a : Fin n := ⟨k+1,by omega⟩
      let b : Fin n := ⟨k+2,by omega⟩
      let c : Fin n := ⟨k+3,by omega⟩
      have hpa : p≠a := by intro h; have hh := congrArg Fin.val h; change 0=k+1 at hh; omega
      have hpb : p≠b := by intro h; have hh := congrArg Fin.val h; change 0=k+2 at hh; omega
      have hpc : p≠c := by intro h; have hh := congrArg Fin.val h; change 0=k+3 at hh; omega
      have hab : a≠b := by intro h; have hh := congrArg Fin.val h; change k+1=k+2 at hh; omega
      have hac : a≠c := by intro h; have hh := congrArg Fin.val h; change k+1=k+3 at hh; omega
      have hbc : b≠c := by intro h; have hh := congrArg Fin.val h; change k+2=k+3 at hh; omega
      exact anchor_from_consecutive hpa hpb hpc hab hac hbc (ih (by omega)) (triples (k+1) (by omega))
  obtain hAlt := all_anchors_indexed_chain (by omega : 2≤n-1) p H j hj hj₀ hc edges
  exact ⟨⟨r,hsr⟩,⟨g,hsg⟩,closure_pair_top_of_body _ _ hAlt⟩

theorem alternating_two_generated_even (n : ℕ) (hn : 8 ≤ n) (ho : Even n) :
    ∃ a b : alternatingGroup (Fin n), Subgroup.closure ({a,b} : Set (alternatingGroup (Fin n)))=⊤ := by
  letI : NeZero n := ⟨by omega⟩
  let p : Fin n := ⟨n-1,by omega⟩
  let v₀ : Fin n := ⟨0,by omega⟩
  let v₁ : Fin n := ⟨1,by omega⟩
  let ℓ : Fin n := ⟨n-2,by omega⟩
  let r := Fin.cycleRange ℓ
  let g := tri p v₀ v₁
  let H : Subgroup (Perm (Fin n)) := Subgroup.closure ({r,g} : Set (Perm (Fin n)))
  have hr : r ∈ H := Subgroup.subset_closure (by simp)
  have hg : g ∈ H := Subgroup.subset_closure (by simp)
  have hsr : sign r=1 := by
    change sign (Fin.cycleRange ℓ)=1
    rw [Fin.sign_cycleRange]
    obtain ⟨k,hk⟩ := ho
    change (-1:ℤˣ)^(n-2)=1
    rw [show n-2=2*(k-1) by omega,pow_mul]
    simp
  have hsg : sign g=1 := tri_sign
    (by intro h; have hh := congrArg Fin.val h; change n-1=0 at hh; omega)
    (by intro h; have hh := congrArg Fin.val h; change 0=1 at hh; omega)
  have step (k : ℕ) (hk : k+1<n-1) : r ⟨k,by omega⟩ = ⟨k+1,by omega⟩ := by
    apply Fin.ext
    exact Fin.coe_cycleRange_of_lt (show (⟨k,by omega⟩ : Fin n)<ℓ from by change k<n-2; omega)
  have hp : r p = p := Fin.cycleRange_of_gt (by change n-2<n-1; omega)
  let j : Fin (n-1) → Fin n := fun a => ⟨a.val,by have := a.isLt; omega⟩
  have hj : Function.Injective j := fun a b h => Fin.ext (congrArg (fun x : Fin n => x.val) h)
  have hj₀ (i) : p≠j i := by intro h; have hh := congrArg Fin.val h; change n-1=i.val at hh; have := i.isLt; omega
  have hc (a : Fin n) (ha : a ≠ p) : ∃ i, j i = a := by
    have hA : a.val ≠ n-1 := fun h => ha (Fin.ext h)
    exact ⟨⟨a.val,by have := a.isLt; omega⟩,Fin.ext rfl⟩
  have edges (k : ℕ) (hk : k+1<n-1) :
      tri p (j ⟨k,by omega⟩) (j ⟨k+1,hk⟩) ∈ H := by
    induction k with
    | zero => exact hg
    | succ k ih =>
      have h := H.mul_mem (H.mul_mem hr (ih (by omega))) (H.inv_mem hr)
      rw [conjugate_tri,hp,show j ⟨k,by omega⟩ = ⟨k,by omega⟩ from rfl,
        show j ⟨k+1,by omega⟩ = ⟨k+1,by omega⟩ from rfl,step k (by omega),step (k+1) (by omega)] at h
      exact h
  obtain hAlt := all_anchors_indexed_chain (by omega : 2≤n-1) p H j hj hj₀ hc edges
  exact ⟨⟨r,hsr⟩,⟨g,hsg⟩,closure_pair_top_of_body _ _ hAlt⟩

theorem actual_epimorphisms_surface_count (n k : ℕ) (hn : 8 ≤ n) :
    (n.factorial/2)^k ≤ Nat.card (presEpi n k) := by
  have hex := (Nat.even_or_odd n).elim (alternating_two_generated_even n hn) (alternating_two_generated_odd n hn)
  obtain ⟨a,b,h⟩ := hex
  exact epimorphisms_surface_count n k hn a b h

end OrbifoldFiveSquare
