import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Function
namespace OrbifoldCore
variable {B A ι : Type*} [Group B] [Group A] [Finite A] [IsSimpleGroup A]

theorem intersection_map_top (f : B →* A) (hons : Surjective f)
    (hNC : ∃ a b : A, ¬ Commute a b)
    (N M : Subgroup B) [N.Normal] [M.Normal]
    (hN : N.map f=⊤) (hM : M.map f=⊤) :
    (N ⊓ M).map f=⊤ := by
  have hNorm := (inferInstance : (N ⊓ M).Normal).map f hons
  rcases hNorm.eq_bot_or_eq_top with h|h
  · obtain ⟨a,b,hab⟩ := hNC
    have ha : a ∈ N.map f := hN.symm ▸ Subgroup.mem_top a
    have hb : b ∈ M.map f := hM.symm ▸ Subgroup.mem_top b
    obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Subgroup.mem_map.mp hb
    have hxy := Subgroup.commutator_le_inf _ _ (Subgroup.commutator_mem_commutator hx hy)
    have hmem : f ⁅x,y⁆ ∈ (N ⊓ M).map f := Subgroup.mem_map_of_mem _ hxy
    rw [h,Subgroup.mem_bot,map_commutatorElement] at hmem
    exact (hab (commutatorElement_eq_one_iff_commute.mp hmem)).elim
  · exact h

theorem ker_surjective_other_ker (f g : B →* A) (hf : Surjective f) (hg : Surjective g)
    (hfg : f.ker ≠ g.ker) : g.ker.map f=⊤ := by
  rcases ((inferInstance : g.ker.Normal).map f hf).eq_bot_or_eq_top with h|h
  · exfalso
    have hker : g.ker ≤ f.ker := by
      intro x hx
      have hh : f x ∈ g.ker.map f := Subgroup.mem_map_of_mem _ hx
      rwa [h,Subgroup.mem_bot] at hh
    let u : A →* A := (QuotientGroup.lift g.ker f hker).comp (QuotientGroup.quotientKerEquivOfSurjective g hg).symm.toMonoidHom
    have hu (x : B) : u (g x)=f x := by
      let e := QuotientGroup.quotientKerEquivOfSurjective g hg
      have he : e (QuotientGroup.mk x)=g x := rfl
      change QuotientGroup.lift g.ker f hker (e.symm (g x))=f x
      rw [← he,e.symm_apply_apply]
      rfl
    have huS : Surjective u := by intro y; obtain ⟨x,rfl⟩ := hf y; exact ⟨g x,hu x⟩
    have huI : Injective u := Finite.injective_iff_surjective.mpr huS
    apply hfg
    apply le_antisymm _ hker
    intro x hxf
    apply MonoidHom.mem_ker.mpr
    apply huI
    rw [hu,map_one]
    exact MonoidHom.mem_ker.mp hxf
  · exact h

def kernelCut (f : ι → B →* A) (S : Finset ι) : Subgroup B :=
  ⨅ i : S, (f i.val).ker

theorem mem_kernelCut (f : ι → B →* A) (S : Finset ι) (x : B) :
    x ∈ kernelCut f S ↔ ∀ i ∈ S, f i x=1 := by
  simp [kernelCut,Subgroup.mem_iInf,MonoidHom.mem_ker]

instance kernelCutNormal (f : ι → B →* A) (S : Finset ι) : (kernelCut f S).Normal :=
  Subgroup.normal_iInf_normal fun i => inferInstance

theorem kernelCut_insert [DecidableEq ι] (f : ι → B →* A) (S : Finset ι) (i : ι) :
    kernelCut f (insert i S) = (f i).ker ⊓ kernelCut f S := by
  ext x
  simp only [mem_kernelCut,Finset.mem_insert,Subgroup.mem_inf,MonoidHom.mem_ker]
  constructor
  · exact fun h => ⟨h i (Or.inl rfl),fun j hj => h j (Or.inr hj)⟩
  · rintro ⟨h,h'⟩ j (rfl|hj)
    · exact h
    · exact h' j hj

theorem cut_has_other_surjective [DecidableEq ι] (f : ι → B →* A)
    (hs : ∀ i, Surjective (f i)) (hd : Pairwise fun i j => (f i).ker ≠ (f j).ker)
    (hNC : ∃ a b : A, ¬ Commute a b) (i : ι) (S : Finset ι) (hi : i ∉ S) :
    (kernelCut f S).map (f i) = ⊤ := by
  induction S using Finset.induction_on with
  | empty =>
    have he : kernelCut f ∅=⊤ := by ext x; simp [mem_kernelCut]
    rw [he,← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr (hs i)]
  | insert j S hj ih =>
    have hij : i≠j := fun h => hi (h ▸ Finset.mem_insert_self _ _)
    have hS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
    rw [kernelCut_insert]
    exact intersection_map_top (f i) (hs i) hNC _ _
      (ker_surjective_other_ker (f i) (f j) (hs i) (hs j) (hd hij)) (ih hS)

theorem distinct_epimorphisms_product_surjective [Fintype ι] [DecidableEq ι]
    (f : ι → B →* A) (hs : ∀ i, Surjective (f i))
    (hd : Pairwise fun i j => (f i).ker ≠ (f j).ker) (hNC : ∃ a b : A, ¬ Commute a b) :
    Surjective (fun x (i : ι) => f i x) := by
  intro y
  have hex (i : ι) : ∃ x : B, f i x = y i ∧ ∀ j ≠ i, f j x=1 := by
    have hh := cut_has_other_surjective f hs hd hNC i (Finset.univ.erase i) (Finset.notMem_erase _ _)
    obtain ⟨x,hx,hxx⟩ := Subgroup.mem_map.mp (hh.symm ▸ Subgroup.mem_top (y i))
    exact ⟨x,hxx,fun j hj => (mem_kernelCut f _ _).mp hx j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)⟩
  choose x hxx hrest using hex
  have hin : ∀ S : Finset ι, ∃ z : B, ∀ j : ι, f j z = if j ∈ S then y j else 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1,by simp⟩
    | insert i S hi ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨x i*z,?_⟩
      intro j
      rw [map_mul,hz]
      by_cases h : j=i
      · subst j; simp [hxx,hi]
      · simp [hrest _ _ h,h]
  obtain ⟨z,hz⟩ := hin Finset.univ
  exact ⟨z,funext fun j => by simpa using hz j⟩

section Projection
variable [Fintype ι] [DecidableEq ι]
def coord (i : ι) : (ι → A) →* A := Pi.evalMonoidHom (fun _ => A) i
def single (i : ι) : A →* (ι → A) := MonoidHom.mulSingle (fun _ => A) i

theorem single_normal (i : ι) : (single (A:=A) i).range.Normal := by
  refine ⟨?_⟩
  intro x hx g
  obtain ⟨a,rfl⟩ := hx
  use g i*a*(g i)⁻¹
  funext j
  by_cases h : j=i
  · subst j
    simp [single]
  · simp [single,h]

theorem onto_product_factor (f : (ι → A) →* A) (hs : Surjective f)
    (hcenter : Subgroup.center A = ⊥) :
    ∃ (i : ι) (g : A →* A), Bijective g ∧ f=g.comp (coord i) := by
  let fi (i : ι) := f.comp (single (A:=A) i)
  have norm (i) : (fi i).range.Normal := by
    rw [show fi i = f.comp (single i) from rfl,MonoidHom.range_comp]
    exact (single_normal i).map f hs
  obtain ⟨i,hri⟩ : ∃ i, (fi i).range=⊤ := by
    by_contra! h
    have h' (j) : (fi j).range=⊥ := ((norm j).eq_bot_or_eq_top).resolve_right (h j)
    have hzero : f = 1 := by
      apply MonoidHom.pi_ext
      intro j x
      have hm : fi j x ∈ (fi j).range := ⟨x,rfl⟩
      rw [h' j,Subgroup.mem_bot] at hm
      exact hm
    obtain ⟨x,hx⟩ := exists_ne (1:A)
    obtain ⟨z,rfl⟩ := hs x
    rw [hzero] at hx
    exact hx rfl
  have hsur := MonoidHom.range_eq_top.mp hri
  refine ⟨i,fi i,⟨Finite.injective_iff_surjective.mpr hsur,hsur⟩,?_⟩
  apply MonoidHom.pi_ext
  intro j x
  by_cases h : j=i
  · subst j
    simp [fi,single,coord]
  · have hc : fi j x ∈ Subgroup.center A := by
      rw [Subgroup.mem_center_iff]
      intro z
      obtain ⟨y,rfl⟩ := hsur z
      exact ((Pi.mulSingle_commute (Ne.symm h) y x).map f).eq
    rw [hcenter,Subgroup.mem_bot] at hc
    have he : coord (A:=A) i (Pi.mulSingle j x) = 1 := by
      change Pi.mulSingle (M := fun _ : ι => A) j x i = 1
      exact Pi.mulSingle_eq_of_ne (M := fun _ : ι => A) (Ne.symm h) x
    change fi j x = fi i (coord i (Pi.mulSingle j x))
    rw [hc,he,map_one]
end Projection


section ActualFamily
variable {J : Type*} [Group J] (B : Subgroup J) [B.Normal]
variable (f : B →* A)
def tconj (g : J) : B →* A := f.comp (MulAut.conjNormal (H:=B) g).toMonoidHom

def lifted (N : Subgroup B) : Subgroup J := N.map B.subtype
theorem mem_lifted_iff (N : Subgroup B) (b : B) : b.val ∈ lifted B N ↔ b ∈ N := by
  rw [lifted,Subgroup.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    exact (Subtype.ext he : a=b) ▸ ha
  · exact fun h => ⟨b,h,rfl⟩

theorem same_conjugate_kernel_normalizes (g h : J)
    (he : (tconj B f g).ker=(tconj B f h).ker) :
    h*g⁻¹ ∈ (lifted B f.ker).normalizer := by
  apply Subgroup.mem_normalizer_iff.2
  intro z
  let a := h*g⁻¹
  by_cases hz : z∈B
  · let b : B := ⟨z,hz⟩
    let x := (MulAut.conjNormal (H:=B) g).symm b
    have h1 : (MulAut.conjNormal (H:=B) g) x=b := MulEquiv.apply_symm_apply _ _
    have h2 : (MulAut.conjNormal (H:=B) h) x=(MulAut.conjNormal (H:=B) a) b := by
      change ((MulAut.conjNormal (H:=B) h) * ((MulAut.conjNormal (H:=B) g)⁻¹)) b=_
      rw [← map_inv,← map_mul]
    have hh := SetLike.ext_iff.mp he x
    change f ((MulAut.conjNormal (H:=B) g) x)=1 ↔ f ((MulAut.conjNormal (H:=B) h) x)=1 at hh
    rw [h1,h2] at hh
    rw [← MonoidHom.mem_ker,← MonoidHom.mem_ker,← mem_lifted_iff,← mem_lifted_iff,MulAut.conjNormal_apply] at hh
    exact hh
  · have hm : lifted B f.ker ≤ B := by
      intro y hy
      obtain ⟨b,_,rfl⟩ := Subgroup.mem_map.mp hy
      exact b.property
    constructor
    · exact fun H => (hz (hm H)).elim
    · intro H
      have HH := (inferInstance : B.Normal).conj_mem _ (hm H) a⁻¹
      have : a⁻¹*(a*z*a⁻¹)*(a⁻¹)⁻¹ = z := by simp [mul_assoc]
      rw [this] at HH
      exact (hz HH).elim

end ActualFamily


section Representatives
variable {J : Type*} [Group J] (B : Subgroup J) [B.Normal] (G : Subgroup J) (hBG : B≤G)
variable (f : B →* A)
abbrev Cosets := G ⧸ (B.subgroupOf G)
noncomputable def rep (i : Cosets B G) : G := (QuotientGroup.mk'_surjective (B.subgroupOf G) i).choose
theorem rep_spec (i : Cosets B G) : QuotientGroup.mk' (B.subgroupOf G) (rep B G i) = i :=
  (QuotientGroup.mk'_surjective (B.subgroupOf G) i).choose_spec

noncomputable def fam (i : Cosets B G) : B →* A := tconj B f (rep B G i).val
noncomputable def fullFam : B →* (Cosets B G → A) where
  toFun b i := fam B G f i b
  map_one' := funext fun i => map_one (fam B G f i)
  map_mul' b c := funext fun i => map_mul (fam B G f i) b c

theorem fibration_kernel_in_one_coset (g r : G) (hqr :
    QuotientGroup.mk' (B.subgroupOf G) g = QuotientGroup.mk' (B.subgroupOf G) r) (x:B) :
    tconj B f g.val x=1 ↔ tconj B f r.val x=1 := by
  have hb : g*r⁻¹ ∈ B.subgroupOf G := by
    apply (QuotientGroup.eq_one_iff _).1
    change QuotientGroup.mk' (B.subgroupOf G) (g*r⁻¹)=1
    rw [map_mul,map_inv,hqr,mul_inv_cancel]
  let u : B := ⟨(g*r⁻¹:G).val,hb⟩
  have hu : u.val*r.val=g.val := by change g.val*r.val⁻¹*r.val=g.val; simp
  change f (MulAut.conjNormal g.val x)=1 ↔ f (MulAut.conjNormal r.val x)=1
  rw [← hu,map_mul]
  change f (MulAut.conjNormal u.val (MulAut.conjNormal r.val x))=1 ↔ _
  rw [MulAut.conjNormal_val,MulAut.conj_apply,map_mul,map_mul,map_inv,conj_eq_one_iff]

theorem fullFam_ker_equiv (b : B) :
    b ∈ (fullFam B G f).ker ↔ ∀ g : G, tconj B f g.val b=1 := by
  constructor
  · intro h g
    have hh := congrFun (MonoidHom.mem_ker.mp h) (QuotientGroup.mk' (B.subgroupOf G) g)
    change fam B G f _ b=1 at hh
    exact (fibration_kernel_in_one_coset B G f g _ (rep_spec B G _).symm b).2 hh
  · intro h
    exact MonoidHom.mem_ker.mpr (funext fun i => h (rep B G i))

theorem fullFam_surj [Finite (Cosets B G)] (honto : Surjective f)
    (hNC : ∃ a b : A, ¬ Commute a b) (hNorm : (lifted B f.ker).normalizer=B) :
    Surjective (fullFam B G f) := by
  classical
  letI : Fintype (Cosets B G) := Fintype.ofFinite _
  have hP : Pairwise fun i j : Cosets B G => (fam B G f i).ker ≠ (fam B G f j).ker := by
    intro i j hij he
    have h := same_conjugate_kernel_normalizes B f (rep B G i).val (rep B G j).val he
    rw [hNorm] at h
    have H : (rep B G j)*(rep B G i)⁻¹ ∈ B.subgroupOf G := h
    have Hq : QuotientGroup.mk' (B.subgroupOf G) ((rep B G j)*(rep B G i)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).2 H
    rw [map_mul,map_inv,rep_spec,rep_spec,mul_inv_eq_one] at Hq
    exact hij Hq.symm
  exact distinct_epimorphisms_product_surjective (fam B G f)
    (fun i => honto.comp (MulAut.conjNormal (H:=B) (rep B G i).val).surjective)
    hP hNC

noncomputable def coreInJ : Subgroup J := lifted B (fullFam B G f).ker
theorem coreInJ_le_base : coreInJ B G f ≤ B := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp hx
  exact a.property

theorem coreInJ_eq_normalCore (hBG : B≤G) : coreInJ B G f = ((lifted B f.ker).subgroupOf G).normalCore.map G.subtype := by
  ext x
  constructor
  · intro hx
    obtain ⟨b,hb,rfl⟩ := Subgroup.mem_map.mp hx
    have hG : (⟨b.val,hBG b.property⟩ : G) ∈ ((lifted B f.ker).subgroupOf G).normalCore := by
      intro g
      have hh := (fullFam_ker_equiv B G f b).mp hb g
      change g.val*b.val*g.val⁻¹ ∈ lifted B f.ker
      rw [← MulAut.conjNormal_apply]
      exact (mem_lifted_iff B f.ker _).2 hh
    exact ⟨_,hG,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    have hBase : g.val ∈ B := by
      have ht := ((lifted B f.ker).subgroupOf G).normalCore_le hg
      change g.val ∈ lifted B f.ker at ht
      obtain ⟨b,_,hb⟩ := Subgroup.mem_map.mp ht
      exact hb ▸ b.property
    let b : B := ⟨g.val,hBase⟩
    refine ⟨b,(fullFam_ker_equiv B G f b).2 ?_,rfl⟩
    intro r
    have hh := hg r
    change r.val*b.val*r.val⁻¹ ∈ lifted B f.ker at hh
    rw [← MulAut.conjNormal_apply] at hh
    exact (mem_lifted_iff B f.ker _).mp hh

theorem coreInJ_subgroupOf_eq : (coreInJ B G f).subgroupOf B=(fullFam B G f).ker := by
  ext b
  exact mem_lifted_iff B _ b

instance coreInJ_normalInBase : ((coreInJ B G f).subgroupOf B).Normal :=
  (coreInJ_subgroupOf_eq B G f).symm ▸ inferInstance

theorem coreInJ_base_quotient [Finite (Cosets B G)] (honto : Surjective f)
    (hNC : ∃ a b : A, ¬ Commute a b) (hNorm : (lifted B f.ker).normalizer=B) :
    Nonempty (B ⧸ (coreInJ B G f).subgroupOf B ≃* (Cosets B G → A)) := by
  have hc := coreInJ_subgroupOf_eq B G f
  have hs := fullFam_surj B G f honto hNC hNorm
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hc).trans (QuotientGroup.quotientKerEquivOfSurjective (fullFam B G f) hs)⟩

theorem core_normalizer_in_J [Finite (Cosets B G)] (hBG : B≤G)
    (honto : Surjective f) (hNC : ∃ a b : A, ¬ Commute a b)
    (hNorm : (lifted B f.ker).normalizer=B) :
    (coreInJ B G f).normalizer=G := by
  classical
  letI : Fintype (Cosets B G) := Fintype.ofFinite _
  have hc : Subgroup.center A = ⊥ := by
    rcases (show (Subgroup.center A).Normal from inferInstance).eq_bot_or_eq_top with he|he
    · exact he
    · obtain ⟨a,b,hn⟩ := hNC
      have ha : a ∈ Subgroup.center A := by simp [he]
      exact (hn ((Subgroup.mem_center_iff.mp ha b).symm)).elim
  have hsub : (coreInJ B G f).subgroupOf G = ((lifted B f.ker).subgroupOf G).normalCore := by
    rw [coreInJ_eq_normalCore B G f hBG]
    ext g
    constructor
    · rintro ⟨w,hw,he⟩
      exact (Subtype.ext he : w = g) ▸ hw
    · intro h
      exact ⟨g,h,rfl⟩
  have hnormal : ((coreInJ B G f).subgroupOf G).Normal := hsub.symm ▸ inferInstance
  have hL : coreInJ B G f ≤ lifted B f.ker := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := Subgroup.mem_map.mp hx
    apply (mem_lifted_iff B _ b).2
    have he := (fullFam_ker_equiv B G f b).mp hb (1:G)
    simpa [tconj] using he
  refine le_antisymm ?_ ?_
  swap
  · intro g hg
    apply Subgroup.mem_normalizer_iff.mpr
    intro y
    constructor
    · intro hy
      have hy' : y ∈ G := hBG (coreInJ_le_base B G f hy)
      exact hnormal.conj_mem ⟨y,hy'⟩ hy ⟨g,hg⟩
    · intro hy
      have hgy : g*y*g⁻¹ ∈ G := hBG (coreInJ_le_base B G f hy)
      have hh := hnormal.conj_mem ⟨g*y*g⁻¹,hgy⟩ hy (⟨g,hg⟩ : G)⁻¹
      change g⁻¹*(g*y*g⁻¹)*g⁻¹⁻¹ ∈ coreInJ B G f at hh
      simpa [mul_assoc] using hh
  intro x hx
  let T := tconj B f x
  have hs := fullFam_surj B G f honto hNC hNorm
  have ht := honto.comp (MulAut.conjNormal (H:=B) x).surjective
  have hker : (fullFam B G f).ker ≤ T.ker := by
    intro b hb
    have h1 : b.val ∈ coreInJ B G f := (mem_lifted_iff B _ b).2 hb
    have h2 : x*b.val*x⁻¹ ∈ coreInJ B G f := (Subgroup.mem_normalizer_iff.mp hx b.val).1 h1
    change x*b.val*x⁻¹ ∈ lifted B (fullFam B G f).ker at h2
    have h3 : (MulAut.conjNormal (H:=B) x b).val ∈ lifted B f.ker := by
      rw [MulAut.conjNormal_apply]
      exact hL h2
    exact (mem_lifted_iff B f.ker (MulAut.conjNormal (H:=B) x b)).mp h3
  let e := QuotientGroup.quotientKerEquivOfSurjective (fullFam B G f) hs
  let u : (Cosets B G → A) →* A := (QuotientGroup.lift _ T hker).comp e.symm.toMonoidHom
  have hu (b : B) : u (fullFam B G f b)=T b := by
    have he : e (QuotientGroup.mk b)=fullFam B G f b := rfl
    change QuotientGroup.lift _ T hker (e.symm (fullFam B G f b))=T b
    rw [← he,e.symm_apply_apply]
    rfl
  have huS : Surjective u := by intro y; obtain ⟨b,rfl⟩ := ht y; exact ⟨_,hu b⟩
  obtain ⟨i,p,hp,he⟩ := onto_product_factor u huS hc
  have ek : T.ker=(fam B G f i).ker := by
    ext b
    simp only [MonoidHom.mem_ker,← hu b,he,MonoidHom.comp_apply]
    change p (fam B G f i b)=1 ↔ fam B G f i b=1
    exact ⟨fun h => hp.1 (h.trans (map_one p).symm),fun h => h ▸ map_one p⟩
  have hk := same_conjugate_kernel_normalizes B f x (rep B G i).val ek
  rw [hNorm] at hk
  have hh := G.mul_mem (G.inv_mem (hBG hk)) (rep B G i).property
  simpa [mul_assoc] using hh

end Representatives

section Promotion
variable {I : Type*} [Group I]
open QuotientGroup

theorem factors_trivial {ι C : Type*} [Fintype ι] [Group C]
    (v : (ι → A) →* C) (h : ∀ w : A →* C, w = 1) : v = 1 := by
  classical
  apply MonoidHom.pi_ext
  intro i x
  have he := DFunLike.congr_fun (h (v.comp (single (A:=A) i))) x
  simpa [single] using he

theorem smaller_hom_trivial {C : Type*} [Group C] [Finite C]
    (hcard : Nat.card C < Nat.card A) (v : A →* C) : v=1 := by
  rcases (show v.ker.Normal from inferInstance).eq_bot_or_eq_top with h|h
  · have hv : Injective v := (MonoidHom.ker_eq_bot_iff _).mp h
    exact (not_le_of_gt hcard (Nat.card_le_card_of_injective _ hv)).elim
  · ext x
    exact MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top x)

theorem abelian_hom_trivial {C : Type*} [CommGroup C]
    (hNC : ∃ a b : A, ¬ Commute a b) (v : A →* C) : v=1 := by
  rcases (show v.ker.Normal from inferInstance).eq_bot_or_eq_top with h|h
  · have hv : Injective v := (MonoidHom.ker_eq_bot_iff _).mp h
    obtain ⟨a,b,hab⟩ := hNC
    exact (hab (hv (by simp [mul_comm]))).elim
  · ext x
    exact MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top x)

theorem quotient_test {H C ι : Type*} [Group H] [Group C] [Fintype ι]
    (K : Subgroup H) [K.Normal] (e : H ⧸ K ≃* (ι → A))
    (v : H →* C) (hk : K ≤ v.ker) (ht : ∀ w : A →* C, w = 1) : v=1 := by
  have hh := factors_trivial ((QuotientGroup.lift K v hk).comp e.symm.toMonoidHom) ht
  ext x
  have hh' := DFunLike.congr_fun hh (e (QuotientGroup.mk x))
  change QuotientGroup.lift K v hk (e.symm (e (QuotientGroup.mk x))) = 1 at hh'
  rwa [e.symm_apply_apply] at hh'

theorem orientation_survives {H C ι : Type*} [Group H] [CommGroup C] [Fintype ι]
    (K : Subgroup H) [K.Normal] (e : H ⧸ K ≃* (ι → A))
    (hNC : ∃ a b : A, ¬ Commute a b) (v : H →* C)
    (h0 : ∃ x : H, v x ≠ 1) : ∃ x ∈ K, v x ≠ 1 := by
  by_contra! h
  have kk : K ≤ v.ker := fun x hx => h x hx
  have hv := quotient_test K e v kk (abelian_hom_trivial hNC)
  obtain ⟨x,hx⟩ := h0
  exact hx (DFunLike.congr_fun hv x)

theorem ambient_normalizer_from_cosets {ι : Type*} [Fintype ι]
    (L B G : Subgroup I) (hlb : L≤B) (hbg : B≤G)
    [(L.subgroupOf B).Normal] (e : B ⧸ (L.subgroupOf B) ≃* (ι → A))
    (hN : L.normalizer ⊓ B.normalizer=G)
    [Finite ((L.normalizer : Subgroup I) ⧸ (B.subgroupOf L.normalizer))]
    (hcard : Nat.card (Equiv.Perm ((L.normalizer : Subgroup I) ⧸ (B.subgroupOf L.normalizer))) < Nat.card A) :
    L.normalizer=G := by
  let W := L.normalizer
  have hLW : L≤W := Subgroup.le_normalizer
  have hBW : B≤W := fun b hb => ((hN.symm ▸ hbg hb) : b ∈ L.normalizer ⊓ B.normalizer).1
  let K := B.subgroupOf W
  let D := L.subgroupOf W
  have hDn : D.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hLW).2 le_rfl
  letI := hDn
  let v := MulAction.toPermHom W (W ⧸ K)
  have hD : D ≤ v.ker := by
    rw [← Subgroup.normalCore_eq_ker K]
    exact (Subgroup.normal_le_normalCore (N:=D) (H:=K)).2 (fun _ hx => hlb hx)
  let j := Subgroup.inclusion hBW
  have hj : L.subgroupOf B ≤ (v.comp j).ker := by
    intro x hx
    exact hD (show j x ∈ D from hx)
  have hv := quotient_test (L.subgroupOf B) e (v.comp j) hj (smaller_hom_trivial hcard)
  have hK : K ≤ K.normalCore := by
    rw [Subgroup.normalCore_eq_ker]
    intro x hx
    have hh := DFunLike.congr_fun hv (⟨x.val,hx⟩ : B)
    exact MonoidHom.mem_ker.mpr (show v (j ⟨x.val,hx⟩)=1 from hh)
  have hKn : K.Normal := (le_antisymm hK K.normalCore_le).symm ▸ inferInstance
  have hWB : W≤B.normalizer := (Subgroup.normal_subgroupOf_iff_le_normalizer hBW).1 hKn
  rw [← hN]
  exact le_antisymm (le_inf le_rfl hWB) inf_le_left

noncomputable def ambientCore (B G : Subgroup I) (f : B →* A) : Subgroup I :=
  let J := B.normalizer
  let B' := B.subgroupOf J
  letI : B'.Normal := Subgroup.normal_in_normalizer
  let G' := G.subgroupOf J
  let f' := f.comp (Subgroup.subgroupOfEquivOfLe B.le_normalizer).toMonoidHom
  (coreInJ B' G' f').map J.subtype

theorem full_normalizer_and_orientation {C : Type*} [CommGroup C]
    (B G : Subgroup I) (f : B →* A) (σ : I →* C)
    (hBG : B≤G) (hGJ : G≤B.normalizer)
    [Finite (Cosets (B.subgroupOf B.normalizer) (G.subgroupOf B.normalizer))]
    (honto : Surjective f) (hNC : ∃ a b : A, ¬ Commute a b)
    (hgood : (f.ker.map B.subtype).normalizer ⊓ B.normalizer=B)
    (hor : ∃ b : B, σ b.val ≠ 1)
    [Finite ((ambientCore B G f).normalizer ⧸ (B.subgroupOf (ambientCore B G f).normalizer))]
    (hcard : Nat.card (Equiv.Perm ((ambientCore B G f).normalizer ⧸
      (B.subgroupOf (ambientCore B G f).normalizer))) < Nat.card A) :
    (ambientCore B G f).normalizer=G ∧ ∃ x ∈ ambientCore B G f, σ x ≠ 1 := by
  classical
  let J := B.normalizer
  let B' := B.subgroupOf J
  letI : B'.Normal := Subgroup.normal_in_normalizer
  let G' := G.subgroupOf J
  let E : B' ≃* B := Subgroup.subgroupOfEquivOfLe B.le_normalizer
  let f' := f.comp E.toMonoidHom
  let L' := coreInJ B' G' f'
  let L := ambientCore B G f
  change L.normalizer=G ∧ ∃ x ∈ L, σ x ≠ 1
  have hL : L = L'.map J.subtype := rfl
  letI : Fintype (Cosets B' G') := Fintype.ofFinite _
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
  have nJ : L'.normalizer=G' := core_normalizer_in_J B' G' f' (fun x hx => hBG hx)
    (honto.comp E.surjective) hNC good
  have hLJ : L≤J := by rw [hL]; rintro x ⟨y,hy,rfl⟩; exact y.property
  have hLB : L≤B := by
    rw [hL]
    rintro x ⟨y,hy,rfl⟩
    exact coreInJ_le_base B' G' f' hy
  have hn : L.normalizer ⊓ B.normalizer=G := by
    have hn' : (L.normalizer ⊓ B.normalizer).subgroupOf J = G' := by
      have cl : L.subgroupOf J = L' := by
        rw [hL]
        ext x
        constructor
        · rintro ⟨y,hy,he⟩
          exact (Subtype.ext he : y=x) ▸ hy
        · intro hx
          exact ⟨x,hx,rfl⟩
      rw [← nJ,← cl, ← Subgroup.subgroupOf_normalizer_eq hLJ]
      ext x
      exact ⟨fun hx => hx.1,fun hx => ⟨hx,x.property⟩⟩
    ext x
    constructor
    · intro h
      have hx : x ∈ J := h.2
      change ⟨x,hx⟩ ∈ G'
      rw [← hn']
      exact h
    · intro h
      let x' : J := ⟨x,hGJ h⟩
      have hh : x' ∈ G' := h
      rw [← hn'] at hh
      exact hh
  let p : B →* (Cosets B' G' → A) := (fullFam B' G' f').comp E.symm.toMonoidHom
  have ep : Surjective p := (fullFam_surj B' G' f' (honto.comp E.surjective) hNC good).comp E.symm.surjective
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
  haveI : (L.subgroupOf B).Normal := hk.symm ▸ inferInstance
  let e := (QuotientGroup.quotientMulEquivOfEq hk).trans (QuotientGroup.quotientKerEquivOfSurjective p ep)
  refine ⟨ambient_normalizer_from_cosets L B G hLB hBG e hn hcard,?_⟩
  obtain ⟨b,hb,hh⟩ := orientation_survives (L.subgroupOf B) e hNC (σ.comp B.subtype) hor
  exact ⟨b.val,hb,hh⟩

theorem ambientCore_eq_actual (B G : Subgroup I) (f : B →* A)
    (hBG : B≤G) (hGJ : G≤B.normalizer) :
    ambientCore B G f = ((f.ker.map B.subtype).subgroupOf G).normalCore.map G.subtype := by
  let J := B.normalizer
  let B' := B.subgroupOf J
  letI : B'.Normal := Subgroup.normal_in_normalizer
  let G' := G.subgroupOf J
  let E : B' ≃* B := Subgroup.subgroupOfEquivOfLe B.le_normalizer
  let f' := f.comp E.toMonoidHom
  let M := f.ker.map B.subtype
  have hM : lifted B' f'.ker = M.subgroupOf J := by
    ext x
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨E b,hb,rfl⟩
    · rintro ⟨b,hb,he⟩
      exact ⟨E.symm b,
        MonoidHom.mem_ker.mpr (by change f (E (E.symm b))=1; rw [E.apply_symm_apply]; exact hb),
        Subtype.ext he⟩
  let eG : G' ≃* G := Subgroup.subgroupOfEquivOfLe hGJ
  change (coreInJ B' G' f').map J.subtype = _
  rw [coreInJ_eq_normalCore B' G' f' (fun x hx => hBG hx),hM,Subgroup.map_map]
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨eG a,?_,rfl⟩
    intro g
    exact ha (eG.symm g)
  · rintro ⟨a,ha,rfl⟩
    refine ⟨eG.symm a,?_,rfl⟩
    intro g
    exact ha (eG g)

theorem alternating_degree_bound {X : Type*} [Finite X] (n : ℕ)
    (hn : 3 ≤ n) (hd : Nat.card X < n) :
    Nat.card (Equiv.Perm X) < Nat.card (alternatingGroup (Fin n)) := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have ha : 2*Nat.card (alternatingGroup (Fin n)) = n.factorial := by
    rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_eq_fintype_card,Fintype.card_fin]
  rw [Nat.card_perm]
  rcases n with _|n
  · omega
  have hb := Nat.factorial_le (show Nat.card X ≤ n by omega)
  have hp := Nat.factorial_pos n
  rw [Nat.factorial_succ] at ha
  have hs : 2*n.factorial < (n+1)*n.factorial :=
    Nat.mul_lt_mul_of_pos_right (by omega) hp
  omega

theorem alternating_noncommuting (n : ℕ) (hn : 4 ≤ n) :
    ∃ a b : alternatingGroup (Fin n), ¬ Commute a b := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  let l : Fin n := ⟨3,by omega⟩
  have hij : i≠j := by intro h; have h' := congrArg Fin.val h; change 0 = 1 at h'; omega
  have hik : i≠k := by intro h; have h' := congrArg Fin.val h; change 0 = 2 at h'; omega
  have hil : i≠l := by intro h; have h' := congrArg Fin.val h; change 0 = 3 at h'; omega
  have hjk : j≠k := by intro h; have h' := congrArg Fin.val h; change 1 = 2 at h'; omega
  have hjl : j≠l := by intro h; have h' := congrArg Fin.val h; change 1 = 3 at h'; omega
  have hkl : k≠l := by intro h; have h' := congrArg Fin.val h; change 2 = 3 at h'; omega
  let a : alternatingGroup (Fin n) := ⟨Equiv.swap i j * Equiv.swap j k, by
    change Equiv.Perm.sign (Equiv.swap i j * Equiv.swap j k) = 1
    simp [Equiv.Perm.sign_swap,hij,hjk]⟩
  let b : alternatingGroup (Fin n) := ⟨Equiv.swap j k * Equiv.swap k l, by
    change Equiv.Perm.sign (Equiv.swap j k * Equiv.swap k l) = 1
    simp [Equiv.Perm.sign_swap,hjk,hkl]⟩
  refine ⟨a,b,?_⟩
  intro h
  have hh := congrArg (fun r : alternatingGroup (Fin n) => r.val i) h.eq
  change ((Equiv.swap i j * Equiv.swap j k) * (Equiv.swap j k * Equiv.swap k l)) i =
    ((Equiv.swap j k * Equiv.swap k l) * (Equiv.swap i j * Equiv.swap j k)) i at hh
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def,hij,hik,hil,hjk,hjl,hkl,
    Ne.symm hij,Ne.symm hik,Ne.symm hil,Ne.symm hjk,Ne.symm hjl,Ne.symm hkl] at hh

theorem actual_alternating_core_full_normalizer {C : Type*} [CommGroup C]
    (n : ℕ) (hn : 8 ≤ n) [IsSimpleGroup (alternatingGroup (Fin n))]
    (B G : Subgroup I) (f : B →* alternatingGroup (Fin n)) (σ : I →* C)
    (hBG : B≤G) (hGJ : G≤B.normalizer)
    [Finite (Cosets (B.subgroupOf B.normalizer) (G.subgroupOf B.normalizer))]
    (honto : Surjective f)
    (hgood : (f.ker.map B.subtype).normalizer ⊓ B.normalizer=B)
    (hor : ∃ b : B, σ b.val ≠ 1)
    (D : ℕ) (hDn : D < n)
    [Finite ((ambientCore B G f).normalizer ⧸ (B.subgroupOf (ambientCore B G f).normalizer))]
    (hD : (B.subgroupOf (ambientCore B G f).normalizer).index ≤ D) :
    let L := ((f.ker.map B.subtype).subgroupOf G).normalCore.map G.subtype
    L.normalizer=G ∧ ∃ x ∈ L, σ x ≠ 1 := by
  rw [← ambientCore_eq_actual B G f hBG hGJ]
  apply full_normalizer_and_orientation B G f σ hBG hGJ honto
    (alternating_noncommuting n (by omega)) hgood hor
  apply alternating_degree_bound _ (by omega)
  rw [Subgroup.index_eq_card] at hD
  omega

end Promotion
end OrbifoldCore
