import CircumradiusDirichletExhaustionDraft
import CircumradiusHausdorff

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

set_option maxHeartbeats 1300000 in
theorem compact_strict_convex_exhaustion_at (Ω : Set E) (hΩ : IsOpen Ω) (hC : Convex ℝ Ω)
    (hK : IsCompact (closure Ω)) (c : E) (hc : c∈Ω) :
    ∃ D : ℕ→Set E, (∀ n, IsOpen (D n) ∧ StrictConvex ℝ (D n) ∧ c∈D n ∧
      IsCompact (closure (D n)) ∧ closure (D n)⊆Ω) ∧
      ∀ K : Set E, IsCompact K → K⊆Ω → ∀ᶠ n in atTop,K⊆D n := by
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
  refine ⟨D,?_,?_⟩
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

theorem minimumEnclosingRadius_mono_compact {K L : Set E}
    (hK : IsCompact K) (hL : IsCompact L) (hN : K.Nonempty) (hNL : L.Nonempty) (hsub : K⊆L) :
    minimumEnclosingRadius K≤minimumEnclosingRadius L := by
  obtain ⟨x,hx⟩ := exists_circumcenter K hK hN
  obtain ⟨y,hy⟩ := exists_circumcenter L hL hNL
  rw [minimumEnclosingRadius_eq_of_minimizer K hK hN x hx,minimumEnclosingRadius_eq_of_minimizer L hL hNL y hy]
  obtain ⟨w,hw,hwEq⟩ := enclosingRadiusAt_achieved K hK hN y
  exact (hx y).trans (hwEq.le.trans (enclosingRadiusAt_upper L hL hNL y w (hsub hw)))

set_option maxHeartbeats 1500000 in
theorem enclosing_radii_exhaustion_limit (Ω : Set E) (hΩ : IsOpen Ω) (hC : Convex ℝ Ω)
    (hK : IsCompact (closure Ω)) (c : E) (hc : c∈Ω)
    (hmin : ∀ y,enclosingRadiusAt (closure Ω) c≤enclosingRadiusAt (closure Ω) y)
    (D : ℕ→Set E) (hD : ∀ n,c∈D n ∧ IsCompact (closure (D n)) ∧ closure (D n)⊆Ω)
    (hAll : ∀ K : Set E, IsCompact K → K⊆Ω → ∀ᶠ n in atTop,K⊆D n) :
    Tendsto (fun n=>minimumEnclosingRadius (closure (D n))) atTop
      (𝓝 (enclosingRadiusAt (closure Ω) c)) := by
  let K := closure Ω
  let R := enclosingRadiusAt K c
  have hN : K.Nonempty := ⟨c,subset_closure hc⟩
  have hR : 0<R := positive_circumradius Ω hΩ hK ⟨c,hc⟩ c
  have hKR := minimumEnclosingRadius_eq_of_minimizer K hK hN c hmin
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := min (1/2:ℝ) (ε/(2*R))
  let a := 1-t
  have ht : 0<t := lt_min (by norm_num) (by positivity)
  have ha : 0<a := by dsimp [a]; linarith [min_le_left (1/2:ℝ) (ε/(2*R))]
  have ha₁ : a<1 := by dsimp [a]; linarith
  let J := (fun x=>c+a • (x-c)) '' K
  have hJC : IsCompact J := hK.image (by fun_prop)
  have hJN : J.Nonempty := hN.image _
  have hJΩ : J⊆Ω := homothetic_inner_closure Ω hΩ hC c hc a ha ha₁
  have hJR : minimumEnclosingRadius J=a*R := by
    rw [minimumEnclosingRadius_eq_of_minimizer J hJC hJN (c+a • (c-c))
      (circumcenter_homothety K hK hN c c a ha hmin),enclosingRadiusAt_homothety K hK hN c c a ha]
  filter_upwards [hAll J hJC hJΩ] with n hn
  have hDn := hD n
  have hNc : (closure (D n)).Nonempty := ⟨c,subset_closure hDn.1⟩
  have hhi := minimumEnclosingRadius_mono_compact hDn.2.1 hK hNc hN (hDn.2.2.trans subset_closure)
  have hlo := minimumEnclosingRadius_mono_compact hJC hDn.2.1 hJN hNc (hn.trans subset_closure)
  rw [hKR] at hhi
  rw [hJR] at hlo
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hhi)]
  have hb := mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) (ε/(2*R))) hR.le
  have he : ε/(2*R)*R=ε/2 := by field_simp [hR.ne']
  rw [he] at hb
  dsimp [a] at hlo
  nlinarith only [hlo,hb,hε]

#print axioms compact_strict_convex_exhaustion_at
#print axioms enclosing_radii_exhaustion_limit
end
end Circumradius
