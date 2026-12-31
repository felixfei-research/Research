import CircumradiusPerronCriticalLimit
import CircumradiusDirichletDomainDraft

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]
set_option maxHeartbeats 1300000 in
theorem compact_quadratic_convex_exhaustion_at (Ω : Set E) (hΩ : IsOpen Ω) (hC : Convex ℝ Ω)
    (hK : IsCompact (closure Ω)) (c : E) (hc : c∈Ω) :
    ∃ D : ℕ→Set E, (∀ n, IsOpen (D n) ∧ StrictConvex ℝ (D n) ∧ c∈D n ∧
      IsCompact (closure (D n)) ∧ closure (D n)⊆Ω) ∧
      (∀ K : Set E, IsCompact K → K⊆Ω → ∀ᶠ n in atTop,K⊆D n) ∧
      (∀ n,HasPhysicalQuadraticBoundary (D n)) := by
  let tr := Homeomorph.addLeft c
  let Ω₀ := tr ⁻¹' Ω
  have hO : IsOpen Ω₀ := hΩ.preimage tr.continuous
  have hc0 : (0:E)∈Ω₀ := by simpa [Ω₀,tr]
  have hC0 : Convex ℝ Ω₀ := by
    intro x hx y hy a b ha hb hab
    change c+(a • x+b • y)∈Ω
    have h := hC (show c+x∈Ω from hx) (show c+y∈Ω from hy) ha hb hab
    have he : a • (c+x)+b • (c+y)=c+(a • x+b • y) := by
      rw [smul_add,smul_add]
      have hc : a • c+b • c=c := by rw [←add_smul,hab,one_smul]
      rw [show a • c+a • x+(b • c+b • y)=(a • c+b • c)+(a • x+b • y) by abel,hc]
    rwa [he] at h
  let D := fun n=>tr '' gaugeExhaustion Ω₀ n
  refine ⟨D,?_,?_,?_⟩
  · intro n
    obtain ⟨hOpen,hStrict,hmem,hsub⟩ := gaugeExhaustion_open_strict hO hC0 hc0 n
    have hOpen' : IsOpen (D n) := tr.isOpenMap _ hOpen
    have hsub' : closure (D n)⊆Ω := by
      rw [show D n=tr '' gaugeExhaustion Ω₀ n from rfl,←tr.image_closure]
      rintro _ ⟨x,hx,rfl⟩
      exact hsub hx
    have hmid : c∈D n := ⟨0,hmem,by simp [tr]⟩
    have hComp : IsCompact (closure (D n)) := hK.of_isClosed_subset isClosed_closure (hsub'.trans subset_closure)
    refine ⟨hOpen',?_,hmid,hComp,hsub'⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy a b ha hb hab
    rw [hOpen'.interior_eq]
    have hh := hStrict hx hy (fun h=>hxy (congrArg tr h)) ha hb hab
    rw [hOpen.interior_eq] at hh
    refine ⟨a • x+b • y,hh,?_⟩
    change c+(a • x+b • y)=a • (c+x)+b • (c+y)
    rw [smul_add,smul_add]
    have hc : a • c+b • c=c := by rw [←add_smul,hab,one_smul]
    rw [show a • c+a • x+(b • c+b • y)=(a • c+b • c)+(a • x+b • y) by abel,hc]
  · intro K hK' hsub
    have hpre : IsCompact (tr ⁻¹' K) := by
      have he : tr ⁻¹' K=tr.symm '' K := by
        ext x
        constructor
        · intro hx; exact ⟨tr x,hx,tr.symm_apply_apply x⟩
        · rintro ⟨y,hy,rfl⟩
          change tr (tr.symm y) ∈ K
          rwa [tr.apply_symm_apply]
      rw [he]
      exact hK'.image tr.symm.continuous
    filter_upwards [compact_eventually_in_gaugeExhaustion (Ω:=Ω₀) hO hC0 hc0 hpre
      (fun x hx=>hsub hx)] with n hn
    intro y hy
    refine ⟨tr.symm y,hn ?_,tr.apply_symm_apply y⟩
    change tr (tr.symm y)∈K
    rwa [tr.apply_symm_apply]

  · intro n
    exact physicalQuadraticBoundary_translate (gaugeExhaustion Ω₀ n)
      (gaugeExhaustion_quadratic_boundary hO hC0 hc0 n) c

#print axioms compact_quadratic_convex_exhaustion_at
end
end Circumradius
