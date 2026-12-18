import OrbifoldBad
import OrbifoldCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Basic

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open Filter Equiv Equiv.Perm
open scoped Topology

namespace OrbifoldRelative
local notation "Alt" => fun n : ℕ => alternatingGroup (Fin n)
variable {J : Type*} [Group J] (B : Subgroup J) [B.Normal] [Finite (J ⧸ B)]

theorem eventually_good_surface_epimorphisms
    (k : ℕ) (hk : 20≤k) (chart : B ≃* OrbifoldFiveSquare.Surface k)
    (hAut : ∀ n : ℕ, 8≤n → Nonempty (MulAut (Alt n) ≃* Perm (Fin n)))
    (hNEC : ∀ u : OrbifoldBad.PrimeOver B, ∃ a b r : ℕ,
      Nonempty (OrbifoldBad.NECGeneratorData (OrbifoldBad.overPreimage B u) a b r (Nat.card u.val)) ∧
      (a:ℝ)+b-2+r*(1-(Nat.card u.val:ℝ)⁻¹) = ((k+7:ℕ)-2:ℝ)/(Nat.card u.val)) :
    ∀ᶠ n : ℕ in atTop, 8≤n ∧ ∃ f : B →* Alt n, Function.Surjective f ∧
      (f.ker.map B.subtype).normalizer=B := by
  have hT := OrbifoldBad.actual_bad_epimorphism_proportion_zero B k hk chart hAut hNEC
  filter_upwards [(tendsto_order.1 hT).2 1 zero_lt_one,eventually_ge_atTop 8] with n hr hn
  refine ⟨hn,?_⟩
  by_contra! h
  let E : OrbifoldBad.BadEpi B n ≃ OrbifoldBad.AllEpi B n :=
    { toFun := Subtype.val
      invFun := fun f => ⟨f,h f.val f.property⟩
      left_inv := fun f => Subtype.ext rfl
      right_inv := fun f => rfl }
  have he := Nat.card_congr E
  rw [he] at hr
  have hC := Nat.card_congr (OrbifoldBad.epiEquivOfSurface B k n chart)
  have hlow := OrbifoldFiveSquare.actual_epimorphisms_surface_count n k hn
  have hpos : 0 < n.factorial/2 := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial (by decide) (by omega))
    · decide
  have hc : 0 < Nat.card (OrbifoldBad.AllEpi B n) := by
    rw [hC]
    exact (pow_pos hpos k).trans_le hlow
  rw [div_self (show (Nat.card (OrbifoldBad.AllEpi B n):ℝ) ≠ 0 by exact_mod_cast hc.ne')] at hr
  exact lt_irrefl _ hr

section Ambient
variable {I : Type*} [Group I]
open OrbifoldCore

theorem quotient_core_and_index {A : Type*} [Group A] [Finite A] [IsSimpleGroup A]
    (B G : Subgroup I) (hBG : B≤G) (hGJ : G≤B.normalizer)
    [Finite (Cosets (B.subgroupOf B.normalizer) (G.subgroupOf B.normalizer))]
    (f : B →* A) (honto : Function.Surjective f) (hNC : ∃ a b : A, ¬ Commute a b)
    (hgood : (f.ker.map B.subtype).normalizer ⊓ B.normalizer=B) :
    let L := ambientCore B G f
    ∃ hL : L≤B, ∃ hNormal : (L.subgroupOf B).Normal,
      letI := hNormal
      Nonempty (B ⧸ (L.subgroupOf B) ≃* ((G ⧸ B.subgroupOf G) → A)) ∧
        L.relIndex B = (Nat.card A)^(B.relIndex G) := by
  classical
  let J := B.normalizer
  let B' := B.subgroupOf J
  letI : B'.Normal := Subgroup.normal_in_normalizer
  let G' := G.subgroupOf J
  let E : B' ≃* B := Subgroup.subgroupOfEquivOfLe B.le_normalizer
  let f' := f.comp E.toMonoidHom
  let L' := coreInJ B' G' f'
  let L := ambientCore B G f
  have hL : L = L'.map J.subtype := rfl
  have hLB : L≤B := by
    rw [hL]
    rintro x ⟨y,hy,rfl⟩
    exact coreInJ_le_base B' G' f' hy
  have good : (lifted B' f'.ker).normalizer = B' := by
    have hM : lifted B' f'.ker = (f.ker.map B.subtype).subgroupOf J := by
      ext x
      constructor
      · rintro ⟨b,hb,rfl⟩
        exact ⟨E b,hb,rfl⟩
      · rintro ⟨b,hb,he⟩
        exact ⟨E.symm b,
          MonoidHom.mem_ker.mpr (by change f (E (E.symm b))=1; rw [E.apply_symm_apply]; exact hb),
          Subtype.ext he⟩
    have hMJ : f.ker.map B.subtype ≤ J := by
      rintro x ⟨b,hb,rfl⟩
      exact B.le_normalizer b.property
    rw [hM, ← Subgroup.subgroupOf_normalizer_eq hMJ]
    have hh : ((f.ker.map B.subtype).normalizer ⊓ B.normalizer).subgroupOf J = B' :=
      congrArg (fun H : Subgroup I => H.subgroupOf J) hgood
    rw [← hh]
    ext x
    exact ⟨fun hx => ⟨hx,x.property⟩,fun hx => hx.1⟩
  let p : B →* (Cosets B' G' → A) := (fullFam B' G' f').comp E.symm.toMonoidHom
  have ep : Function.Surjective p :=
    (fullFam_surj B' G' f' (honto.comp E.surjective) hNC good).comp E.symm.surjective
  have hk : L.subgroupOf B = p.ker := by
    ext b
    constructor
    · intro hb
      change b.val ∈ L at hb
      rw [hL] at hb
      obtain ⟨w,hw,he⟩ := Subgroup.mem_map.mp hb
      exact (mem_lifted_iff B' _ (E.symm b)).mp
        (show (E.symm b).val ∈ L' from (show w=(E.symm b).val from Subtype.ext he) ▸ hw)
    · intro hb
      exact ⟨(E.symm b).val,(mem_lifted_iff B' _ (E.symm b)).2 hb,rfl⟩
  haveI nL : (L.subgroupOf B).Normal := hk.symm ▸ inferInstance
  haveI nBG : (B.subgroupOf G).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hBG).2 hGJ
  let eG : G' ≃* G := Subgroup.subgroupOfEquivOfLe hGJ
  have bG : (B'.subgroupOf G').map eG.toMonoidHom = B.subgroupOf G := by
    ext g
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hg
      exact ⟨eG.symm g,hg,eG.apply_symm_apply g⟩
  let eQ : Cosets B' G' ≃* (G ⧸ B.subgroupOf G) :=
    QuotientGroup.congr (B'.subgroupOf G') (B.subgroupOf G) eG bG
  let eP : (Cosets B' G'→A) ≃* ((G ⧸ B.subgroupOf G) → A) :=
    { toFun := fun x y => x (eQ.symm y)
      invFun := fun x y => x (eQ y)
      left_inv := fun x => by funext y; simp
      right_inv := fun x => by funext y; simp
      map_mul' := fun _ _ => rfl }
  let e := ((QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective p ep)).trans eP
  haveI : Finite (G ⧸ B.subgroupOf G) := Finite.of_equiv _ eQ.toEquiv
  refine ⟨hLB,nL,⟨e⟩,?_⟩
  change (L.subgroupOf B).index = (Nat.card A)^((B.subgroupOf G).index)
  rw [Subgroup.index_eq_card,Subgroup.index_eq_card,Nat.card_congr e.toEquiv,Nat.card_fun]

theorem internal_cosets_equiv (B G : Subgroup I) (hBG : B≤G) (hGJ : G≤B.normalizer) :
    Nonempty (Cosets (B.subgroupOf B.normalizer) (G.subgroupOf B.normalizer) ≃ (G ⧸ B.subgroupOf G)) := by
  let J := B.normalizer
  let B' := B.subgroupOf J
  letI : B'.Normal := Subgroup.normal_in_normalizer
  let G' := G.subgroupOf J
  haveI nBG : (B.subgroupOf G).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hBG).2 hGJ
  let eG : G' ≃* G := Subgroup.subgroupOfEquivOfLe hGJ
  have hmap : (B'.subgroupOf G').map eG.toMonoidHom = B.subgroupOf G := by
    ext g
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hg
      exact ⟨eG.symm g,hg,eG.apply_symm_apply g⟩
  exact ⟨(QuotientGroup.congr (B'.subgroupOf G') (B.subgroupOf G) eG hmap).toEquiv⟩

theorem local_good_implies_ambient (B : Subgroup I) {A : Type*} [Group A]
    (f' : B.subgroupOf B.normalizer →* A)
    (hGood : (f'.ker.map (B.subgroupOf B.normalizer).subtype).normalizer = B.subgroupOf B.normalizer) :
    let E : B.subgroupOf B.normalizer ≃* B := Subgroup.subgroupOfEquivOfLe B.le_normalizer
    let f := f'.comp E.symm.toMonoidHom
    (f.ker.map B.subtype).normalizer ⊓ B.normalizer = B := by
  let J := B.normalizer
  let B' := B.subgroupOf J
  let E : B' ≃* B := Subgroup.subgroupOfEquivOfLe B.le_normalizer
  let f := f'.comp E.symm.toMonoidHom
  let M := f.ker.map B.subtype
  have hMJ : M≤J := by rintro x ⟨b,hb,rfl⟩; exact B.le_normalizer b.property
  have hm : M.subgroupOf J=f'.ker.map B'.subtype := by
    ext x
    constructor
    · rintro ⟨b,hb,he⟩
      exact ⟨E.symm b,hb,Subtype.ext he⟩
    · rintro ⟨b,hb,rfl⟩
      refine ⟨E b,?_,rfl⟩
      change f' (E.symm (E b))=1
      rw [E.symm_apply_apply]
      exact hb
  have h' : M.normalizer.subgroupOf J = B' := by
    rw [Subgroup.subgroupOf_normalizer_eq hMJ,hm,hGood]
  change M.normalizer ⊓ J=B
  ext x
  constructor
  · intro hx
    have hh : (⟨x,hx.2⟩ : J) ∈ M.normalizer.subgroupOf J := hx.1
    rw [h'] at hh
    exact hh
  · intro hx
    have hh : (⟨x,B.le_normalizer hx⟩ : J) ∈ B' := hx
    rw [← h'] at hh
    exact ⟨hh,B.le_normalizer hx⟩

theorem relative_all_large_alt_cores
    (B G : Subgroup I) {O : Type*} [CommGroup O] (σ : I→* O)
    (hBG : B≤G) (hGJ : G≤B.normalizer)
    [Finite (G ⧸ B.subgroupOf G)]
    [Finite ((B.normalizer : Subgroup I) ⧸ B.subgroupOf B.normalizer)]
    (hor : ∃ b : B, σ b.val ≠ 1)
    (k : ℕ) (hk : 20≤k)
    (chart : B.subgroupOf B.normalizer ≃* OrbifoldFiveSquare.Surface k)
    (hAut : ∀ n : ℕ, 8≤n → Nonempty (MulAut (Alt n) ≃* Perm (Fin n)))
    (hSimple : ∀ n : ℕ, 8≤n → IsSimpleGroup (Alt n))
    (hNEC : ∀ u : OrbifoldBad.PrimeOver (B.subgroupOf B.normalizer), ∃ a b r : ℕ,
      Nonempty (OrbifoldBad.NECGeneratorData
        (OrbifoldBad.overPreimage (B.subgroupOf B.normalizer) u) a b r (Nat.card u.val)) ∧
      (a:ℝ)+b-2+r*(1-(Nat.card u.val:ℝ)⁻¹) = ((k+7:ℕ)-2:ℝ)/(Nat.card u.val))
    (D : ℕ) (hDeg : ∀ L : Subgroup I, L≤B → B≤L.normalizer → 0<L.relIndex B →
      (B.subgroupOf L.normalizer).FiniteIndex ∧ (B.subgroupOf L.normalizer).index≤D) :
    ∀ᶠ n : ℕ in atTop, 8≤n ∧ ∃ L : Subgroup I, L≤B ∧ L.normalizer=G ∧
      (∃ x ∈ L, σ x≠1) ∧ 0<L.relIndex G ∧ L.relIndex B=(Nat.card (Alt n))^(B.relIndex G) ∧
      ∃ hNormal : (L.subgroupOf B).Normal, letI := hNormal
        Nonempty (B ⧸ (L.subgroupOf B) ≃* ((G ⧸ B.subgroupOf G) → Alt n)) := by
  classical
  let J := B.normalizer
  let B' := B.subgroupOf J
  letI : B'.Normal := Subgroup.normal_in_normalizer
  have eQ := Classical.choice (internal_cosets_equiv B G hBG hGJ)
  letI : Finite (Cosets B' (G.subgroupOf J)) := Finite.of_equiv (G ⧸ B.subgroupOf G) eQ.symm
  have hg := eventually_good_surface_epimorphisms B' k hk chart hAut hNEC
  filter_upwards [hg,eventually_ge_atTop (D+1)] with n h hD
  obtain ⟨hn,f',hf',hg'⟩ := h
  letI := hSimple n hn
  let E : B' ≃* B := Subgroup.subgroupOfEquivOfLe B.le_normalizer
  let f := f'.comp E.symm.toMonoidHom
  let L := ambientCore B G f
  have ho : Function.Surjective f := hf'.comp E.symm.surjective
  have hgood : (f.ker.map B.subtype).normalizer ⊓ J=B := local_good_implies_ambient B f' hg'
  have hnC := alternating_noncommuting n (by omega)
  obtain ⟨hLB,nL,e,hi⟩ := quotient_core_and_index B G hBG hGJ f ho hnC hgood
  have hBN : B≤L.normalizer := (Subgroup.normal_subgroupOf_iff_le_normalizer hLB).mp nL
  have hin : 0 < L.relIndex B := hi ▸ pow_pos Nat.card_pos _
  obtain ⟨hF,hD'⟩ := hDeg L hLB hBN hin
  letI := hF
  have hnn := actual_alternating_core_full_normalizer n hn B G f σ hBG hGJ ho hgood hor
    D (by omega) hD'
  rw [← ambientCore_eq_actual B G f hBG hGJ] at hnn
  have hG : 0 < B.relIndex G := by
    change 0 < (B.subgroupOf G).index
    rw [Subgroup.index_eq_card]
    exact Nat.card_pos
  have hLG : 0 < L.relIndex G := by
    rw [← Subgroup.relIndex_mul_relIndex L B G hLB hBG]
    exact Nat.mul_pos hin hG
  exact ⟨hn,L,hLB,hnn.1,hnn.2,hLG,hi,nL,e⟩


theorem alternating_card_strict (n m : ℕ) (hn : 8≤n) (hnm : n<m) :
    Nat.card (Alt n)<Nat.card (Alt m) := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hN : 2*Nat.card (Alt n)=n.factorial := by
    rw [two_mul_nat_card_alternatingGroup,Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_fin]
  have hM : 2*Nat.card (Alt m)=m.factorial := by
    rw [two_mul_nat_card_alternatingGroup,Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_fin]
  have h := Nat.factorial_lt_of_lt (by omega : 0<n) hnm
  omega

theorem actual_relative_group_theorem
    (B G : Subgroup I) {O : Type*} [CommGroup O] (σ : I→* O)
    (hBG : B≤G) (hGJ : G≤B.normalizer)
    [Finite (G ⧸ B.subgroupOf G)]
    [Finite ((B.normalizer : Subgroup I) ⧸ B.subgroupOf B.normalizer)]
    (hor : ∃ b : B, σ b.val ≠ 1)
    (k : ℕ) (hk : 20≤k)
    (chart : B.subgroupOf B.normalizer ≃* OrbifoldFiveSquare.Surface k)
    (hAut : ∀ n : ℕ, 8≤n → Nonempty (MulAut (Alt n) ≃* Perm (Fin n)))
    (hSimple : ∀ n : ℕ, 8≤n → IsSimpleGroup (Alt n))
    (hNEC : ∀ u : OrbifoldBad.PrimeOver (B.subgroupOf B.normalizer), ∃ a b r : ℕ,
      Nonempty (OrbifoldBad.NECGeneratorData
        (OrbifoldBad.overPreimage (B.subgroupOf B.normalizer) u) a b r (Nat.card u.val)) ∧
      (a:ℝ)+b-2+r*(1-(Nat.card u.val:ℝ)⁻¹) = ((k+7:ℕ)-2:ℝ)/(Nat.card u.val))
    (D : ℕ) (hDeg : ∀ L : Subgroup I, L≤B → B≤L.normalizer → 0<L.relIndex B →
      (B.subgroupOf L.normalizer).FiniteIndex ∧ (B.subgroupOf L.normalizer).index≤D) :
    ∃ n₀ ≥ 8, ∃ L : ℕ→Subgroup I, Function.Injective L ∧ ∀ j : ℕ,
      L j≤B ∧ (L j).normalizer=G ∧
      (∃ x ∈ L j, σ x≠1) ∧ 0<(L j).relIndex G ∧
      (L j).relIndex B=(Nat.card (Alt (n₀+j)))^(B.relIndex G) ∧
      ∃ hNormal : ((L j).subgroupOf B).Normal, letI := hNormal
        Nonempty (B ⧸ ((L j).subgroupOf B) ≃* ((G ⧸ B.subgroupOf G) → Alt (n₀+j))) := by
  classical
  have he := relative_all_large_alt_cores B G σ hBG hGJ hor k hk chart hAut hSimple hNEC D hDeg
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.1 he
  let n₀ := max a 8
  have hn₀ : 8≤n₀ := le_max_right _ _
  have hf (i : ℕ) := (ha (n₀+i) (by dsimp [n₀]; omega)).2
  choose L hfL using hf
  have hi (i : ℕ) : (L i).relIndex B=(Nat.card (Alt (n₀+i)))^(B.relIndex G) :=
    (hfL i).2.2.2.2.1
  have hG : B.relIndex G ≠ 0 := by
    change (B.subgroupOf G).index ≠ 0
    rw [Subgroup.index_eq_card]
    exact Nat.card_pos.ne'
  refine ⟨n₀,hn₀,L,?_,hfL⟩
  intro i j hij
  rcases lt_trichotomy i j with hh|hh|hh
  · have hcard := alternating_card_strict (n₀+i) (n₀+j) (by omega) (by omega)
    have hp := Nat.pow_lt_pow_left hcard hG
    rw [← hi i,← hi j,hij] at hp
    exact (lt_irrefl _ hp).elim
  · exact hh
  · have hcard := alternating_card_strict (n₀+j) (n₀+i) (by omega) (by omega)
    have hp := Nat.pow_lt_pow_left hcard hG
    rw [← hi j,← hi i,hij] at hp
    exact (lt_irrefl _ hp).elim


end Ambient
section ModFive
abbrev C5 := Multiplicative (ZMod 5)
abbrev V5 (m : ℕ) := Multiplicative (Fin m → ZMod 5)

def squareWord (m : ℕ) : FreeGroup (Option (Fin m)) :=
  ((List.ofFn fun i : Fin m => (FreeGroup.of (some i))^2).prod) * (FreeGroup.of none)^2
abbrev SurfaceAny (m : ℕ) := PresentedGroup ({squareWord m} : Set (FreeGroup (Option (Fin m))))

def charCore (K : Type*) [Group K] : Subgroup K :=
  ⨅ f : K →* C5, f.ker

theorem mem_charCore {K : Type*} [Group K] (x : K) :
    x∈charCore K ↔ ∀ f : K →* C5, f x=1 := by
  simp [charCore,Subgroup.mem_iInf,MonoidHom.mem_ker]

instance charCore_characteristic (K : Type*) [Group K] : (charCore K).Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro e x hx
  change e x∈charCore K
  exact (mem_charCore (e x)).mpr (fun f => (mem_charCore x).mp hx (f.comp e.toMonoidHom))

def vecSeed {m : ℕ} : Option (Fin m) → V5 m
  | some i => Multiplicative.ofAdd (Pi.single i 1)
  | none => Multiplicative.ofAdd (fun _ => -1)

@[simp] theorem vecSeed_some {m : ℕ} (i j : Fin m) :
    (vecSeed (some i)).toAdd j = if i=j then 1 else 0 := by
  simp [vecSeed,Pi.single_apply,eq_comm]

theorem list_prod_toAdd {V : Type*} [AddMonoid V] (xs : List (Multiplicative V)) :
    xs.prod.toAdd = (xs.map Multiplicative.toAdd).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [toAdd_mul,ih]

theorem vecSeed_relator (m : ℕ) :
    FreeGroup.lift (@vecSeed m) (squareWord m)=1 := by
  classical
  apply Multiplicative.toAdd.injective
  rw [squareWord,map_mul,map_pow,map_list_prod]
  simp only [List.map_ofFn,Function.comp_apply,map_pow,FreeGroup.lift_apply_of,toAdd_mul,
    toAdd_pow,toAdd_one,list_prod_toAdd,List.sum_ofFn]
  ext j
  simp only [Pi.add_apply,Pi.zero_apply,Pi.smul_apply,vecSeed,Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · norm_num
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij.symm]
  · simp

noncomputable def phi5 (m : ℕ) : SurfaceAny m→* V5 m :=
  PresentedGroup.toGroup (fun r hr => by
    rw [Set.mem_singleton_iff.mp hr]
    exact vecSeed_relator m)

theorem phi5_on_gen (m : ℕ) (i : Option (Fin m)) :
    phi5 m (PresentedGroup.of i)=vecSeed i := PresentedGroup.toGroup.of _

theorem phi5_surj (m : ℕ) : Function.Surjective (phi5 m) := by
  classical
  intro v
  refine ⟨(List.ofFn fun i : Fin m =>
    (PresentedGroup.of (some i) : SurfaceAny m)^(v.toAdd i).val).prod,?_⟩
  apply Multiplicative.toAdd.injective
  rw [map_list_prod]
  simp only [List.map_ofFn,Function.comp_apply,map_pow,phi5_on_gen,list_prod_toAdd,toAdd_pow,List.sum_ofFn]
  ext j
  simp only [Finset.sum_apply,Pi.smul_apply,vecSeed]
  rw [Finset.sum_eq_single j]
  · simp [nsmul_eq_mul,ZMod.natCast_zmod_val]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij.symm]
  · simp

def weightedChar {m : ℕ} (w : Fin m→ZMod 5) : V5 m →* C5 where
  toFun x := Multiplicative.ofAdd (∑ i, x.toAdd i*w i)
  map_one' := by apply Multiplicative.toAdd.injective; simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_mul,add_mul,Finset.sum_add_distrib]

theorem character_sum_and_last (m : ℕ) (f : SurfaceAny m →* C5) :
    (f (PresentedGroup.of none)).toAdd =
      -(∑ i : Fin m, (f (PresentedGroup.of (some i))).toAdd) := by
  have hS : squareWord m ∈ ({squareWord m} : Set (FreeGroup (Option (Fin m)))) := by simp
  have h1 := congrArg f (PresentedGroup.one_of_mem hS)
  let F := f.comp (PresentedGroup.mk ({squareWord m} : Set (FreeGroup (Option (Fin m)))))
  have h : F (squareWord m)=1 := by simpa [F] using h1
  rw [squareWord,map_mul,map_pow,map_list_prod] at h
  have ha := congrArg Multiplicative.toAdd h
  simp only [List.map_ofFn, Function.comp_apply, map_pow, toAdd_mul, toAdd_pow,
    toAdd_one, list_prod_toAdd,List.sum_ofFn] at ha
  change (∑ i : Fin m, (2:ℕ) • (f (PresentedGroup.of (some i))).toAdd) +
    (2:ℕ) • (f (PresentedGroup.of none)).toAdd=0 at ha
  rw [← Finset.smul_sum, nsmul_eq_mul, nsmul_eq_mul,← mul_add] at ha
  have hInv : (3:ZMod 5)*2=1 := by decide
  have hz := congrArg (fun y : ZMod 5 => 3*y) ha
  change (3:ZMod 5)*(2*((∑ i : Fin m, (f (PresentedGroup.of (some i))).toAdd)+
    (f (PresentedGroup.of none)).toAdd)) = 3*0 at hz
  rw [← mul_assoc,hInv,one_mul,mul_zero] at hz
  exact eq_neg_of_add_eq_zero_right hz

theorem character_factors_phi (m : ℕ) (f : SurfaceAny m→*C5) :
    f = (weightedChar (fun i : Fin m => (f (PresentedGroup.of (some i))).toAdd)).comp (phi5 m) := by
  apply PresentedGroup.ext
  intro i
  rw [MonoidHom.comp_apply,phi5_on_gen]
  cases i with
  | none =>
    apply Multiplicative.toAdd.injective
    rw [character_sum_and_last m f]
    simp [weightedChar,vecSeed,Finset.sum_neg_distrib]
  | some i =>
    apply Multiplicative.toAdd.injective
    change (f (PresentedGroup.of (some i))).toAdd =
      ∑ j : Fin m, (Pi.single (M := fun _ : Fin m => ZMod 5) i 1) j * (f (PresentedGroup.of (some j))).toAdd
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp

theorem charCore_surface_eq_ker (m : ℕ) : charCore (SurfaceAny m)=(phi5 m).ker := by
  ext x
  constructor
  · intro hx
    apply MonoidHom.mem_ker.mpr
    apply Multiplicative.toAdd.injective
    ext i
    let ev : V5 m →* C5 :=
      { toFun := fun v => Multiplicative.ofAdd (v.toAdd i)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have h := (mem_charCore x).mp hx (ev.comp (phi5 m))
    exact congrArg Multiplicative.toAdd h
  · intro hx
    apply (mem_charCore x).mpr
    intro f
    rw [character_factors_phi m f,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]

theorem exact_mod_five_index (m : ℕ) :
    (charCore (SurfaceAny m)).index=5^m := by
  rw [charCore_surface_eq_ker,Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (phi5 m) (phi5_surj m)).toEquiv]
  change Nat.card (Fin m→ZMod 5)=5^m
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]

theorem charCore_transport {K H : Type*} [Group K] [Group H] (e : K ≃* H) :
    (charCore K).map e.toMonoidHom = charCore H := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (mem_charCore _).mpr fun f => (mem_charCore _).mp hy (f.comp e.toMonoidHom)
  · intro hx
    refine ⟨e.symm x,?_,e.apply_symm_apply x⟩
    exact (mem_charCore _).mpr fun f => (mem_charCore _).mp hx (f.comp e.symm.toMonoidHom)

theorem in_charCore_pow_five {K : Type*} [Group K] (x : K) : x^5∈charCore K := by
  apply (mem_charCore _).mpr
  intro f
  rw [map_pow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,toAdd_one,nsmul_eq_mul]
  rw [show ((5:ℕ):ZMod 5)=0 by decide,zero_mul]

def chosenB {I : Type*} [Group I] (K : Subgroup I) := (charCore K).map K.subtype

theorem chosenB_le {I : Type*} [Group I] (K : Subgroup I) : chosenB K≤K := by
  rintro x ⟨a,ha,rfl⟩
  exact a.property

theorem chosenB_index {I : Type*} [Group I] (K : Subgroup I) (m : ℕ)
    (chart : K ≃* SurfaceAny m) : (chosenB K).relIndex K=5^m := by
  have h : (chosenB K).subgroupOf K=charCore K := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact (Subtype.ext he : y=x) ▸ hy
    · intro h; exact ⟨x,h,rfl⟩
  change ((chosenB K).subgroupOf K).index=_
  rw [h]
  have hh := Subgroup.index_map_equiv (charCore K) chart
  change ((charCore K).map chart.toMonoidHom).index=(charCore K).index at hh
  rw [charCore_transport chart,exact_mod_five_index] at hh
  exact hh.symm

theorem charCore_map_normal {H : Type*} [Group H] (K : Subgroup H) [K.Normal] :
    ((charCore K).map K.subtype).Normal := by
  constructor
  rintro _ ⟨b,hb,rfl⟩ g
  let M : MulAut K := MulAut.conjNormal g
  have hm := Subgroup.characteristic_iff_le_comap.mp (inferInstance : (charCore K).Characteristic) M
  exact ⟨M b,hm hb,rfl⟩

theorem chosenB_normalizer {I : Type*} [Group I] (K G : Subgroup I) (hKG : K≤G)
    (hGK : G≤K.normalizer) : G≤(chosenB K).normalizer := by
  let K' := K.subgroupOf G
  letI : K'.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hKG).2 hGK
  let E : K' ≃* K := Subgroup.subgroupOfEquivOfLe hKG
  have hh : (chosenB K).subgroupOf G=(charCore K').map K'.subtype := by
    have hc := charCore_transport E
    ext x
    constructor
    · rintro ⟨k,hk,he⟩
      have hy : k∈(charCore K').map E.toMonoidHom := hc.symm ▸ hk
      obtain ⟨y,hy,hyE⟩ := Subgroup.mem_map.mp hy
      exact ⟨y,hy,Subtype.ext (congrArg Subtype.val hyE |>.trans he)⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨E y,hc ▸ Subgroup.mem_map_of_mem E.toMonoidHom hy,rfl⟩
  apply (Subgroup.normal_subgroupOf_iff_le_normalizer ((chosenB_le K).trans hKG)).1
  rw [hh]
  exact charCore_map_normal K'

theorem chosenB_orientation {I O : Type*} [Group I] [Group O] (K : Subgroup I) (σ : I→* O)
    (hσ : ∀ x:I, (σ x)^2=1) (hOrient : ∃ a:K, σ a.val≠1) :
    ∃ b : chosenB K, σ b.val≠1 := by
  obtain ⟨a,ha⟩ := hOrient
  have hB : ((a^5 : K).val) ∈ chosenB K := ⟨a^5,in_charCore_pow_five a,rfl⟩
  refine ⟨⟨_,hB⟩,?_⟩
  change σ (a.val^5)≠1
  rw [map_pow,show (σ a.val)^5=(σ a.val)^2*(σ a.val)^2*σ a.val by group,
    hσ,one_mul,one_mul]
  exact ha

def enlargedParam (m : ℕ) := 2+5^m*(m-1)-7

theorem enlarged_param_genus {m : ℕ} (hm : 2≤m) :
    20≤enlargedParam m ∧ enlargedParam m+7=2+5^m*(m-1) := by
  have hP : 25≤5^m := by
    change 5^2≤5^m
    exact Nat.pow_le_pow_right (by decide) hm
  have hh := Nat.le_mul_of_pos_right (5^m) (by omega : 0<m-1)
  unfold enlargedParam
  omega


end ModFive
section CompleteRelative
variable {I : Type*} [Group I]

/-- The group-theoretic part of the relative theorem.
The surface chart at the enlarged genus and the NEC overgroup and index facts are the geometric inputs. -/
theorem actual_relative_after_modfive_enlargement
    (K G : Subgroup I) (hKG : K≤G) (hGK : G≤K.normalizer)
    [(K.subgroupOf G).FiniteIndex]
    (m : ℕ) (hm : 2≤m) (chartK : K ≃* SurfaceAny m)
    (σ : I→* Multiplicative (ZMod 2)) (hor : ∃ a : K, σ a.val≠1)
    (hTF : ∀ x∈K, ∀ p : ℕ, 0<p → x^p=1 → x=1)
    [Finite (((chosenB K).normalizer : Subgroup I) ⧸ (chosenB K).subgroupOf (chosenB K).normalizer)]
    (chartB : (chosenB K).subgroupOf (chosenB K).normalizer ≃* OrbifoldFiveSquare.Surface (enlargedParam m))
    (hAut : ∀ n : ℕ, 8≤n → Nonempty (MulAut (Alt n) ≃* Perm (Fin n)))
    (hSimple : ∀ n : ℕ, 8≤n → IsSimpleGroup (Alt n))
    (hNEC : ∀ u : OrbifoldBad.PrimeOver ((chosenB K).subgroupOf (chosenB K).normalizer),
      ∃ a b r : ℕ,
      Nonempty (OrbifoldBad.NECGeneratorData (OrbifoldBad.overPreimage
        ((chosenB K).subgroupOf (chosenB K).normalizer) u) a b r (Nat.card u.val)) ∧
      (a:ℝ)+b-2+r*(1-(Nat.card u.val:ℝ)⁻¹) =
        ((enlargedParam m+7:ℕ)-2:ℝ)/(Nat.card u.val))
    (hDeg : ∀ L : Subgroup I, L≤chosenB K → chosenB K≤L.normalizer → 0<L.relIndex (chosenB K) →
      ((chosenB K).subgroupOf L.normalizer).FiniteIndex ∧
        ((chosenB K).subgroupOf L.normalizer).index≤84*((enlargedParam m+7)-2)) :
    let B := chosenB K
    B≤K ∧ G≤B.normalizer ∧ B.relIndex K=5^m ∧ Odd (B.relIndex K) ∧
    ∃ n₀ ≥ 8, ∃ L : ℕ→Subgroup I, Function.Injective L ∧ ∀ j : ℕ,
      L j≤B ∧ (L j).normalizer=G ∧ (∃ x ∈ L j, σ x≠1) ∧ 0<(L j).relIndex G ∧
      (∀ x∈L j, ∀ p : ℕ, 0<p → x^p=1 → x=1) ∧
      (L j).relIndex B=(Nat.card (Alt (n₀+j)))^(B.relIndex G) ∧
      ∃ hNormal : ((L j).subgroupOf B).Normal, letI := hNormal
        Nonempty (B ⧸ ((L j).subgroupOf B) ≃* ((G ⧸ B.subgroupOf G) → Alt (n₀+j))) := by
  let B := chosenB K
  let k := enlargedParam m
  have hBK : B≤K := chosenB_le K
  have hBG : B≤G := hBK.trans hKG
  have hGB : G≤B.normalizer := chosenB_normalizer K G hKG hGK
  have hI : B.relIndex K=5^m := chosenB_index K m chartK
  have hOdd : Odd (B.relIndex K) := by rw [hI]; exact (by decide : Odd (5:ℕ)).pow
  have hσ (x : I) : (σ x)^2=1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow,toAdd_one,nsmul_eq_mul,show ((2:ℕ):ZMod 2)=0 by decide,zero_mul]
  have hOrient := chosenB_orientation K σ hσ hor
  have hFinite : 0<B.relIndex G := by
    rw [← Subgroup.relIndex_mul_relIndex B K G hBK hKG,hI]
    have hK : 0<K.relIndex G := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
    exact Nat.mul_pos (pow_pos (by decide) _) hK
  letI : (B.subgroupOf G).FiniteIndex := ⟨hFinite.ne'⟩
  have h := actual_relative_group_theorem B G σ hBG hGB hOrient k (enlarged_param_genus hm).1
    chartB hAut hSimple hNEC (84*((k+7)-2)) hDeg
  obtain ⟨n,hn,L,hInj,hL⟩ := h
  refine ⟨hBK,hGB,hI,hOdd,n,hn,L,hInj,?_⟩
  intro j
  obtain ⟨hSub,hNorm,hO,hFi,hCard,hN,hEq⟩ := hL j
  exact ⟨hSub,hNorm,hO,hFi,fun x hx p hp he => hTF x (hBK (hSub hx)) p hp he,hCard,hN,hEq⟩

end CompleteRelative
end OrbifoldRelative
#print axioms OrbifoldRelative.eventually_good_surface_epimorphisms
