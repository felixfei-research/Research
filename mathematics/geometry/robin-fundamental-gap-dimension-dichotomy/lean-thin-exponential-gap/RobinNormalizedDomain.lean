import RobinThinDiameter
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.OrderIso

open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace RobinThin

def domainDistances {k : ℕ} (S : Set (ThinPoint k)) : Set ℝ :=
  {t | ∃ u∈S,∃ v∈S,t=thinEuclidDistance u v}

noncomputable def normalizedThinDomain (k : ℕ) (D ε : ℝ) : Set (ThinPoint k) :=
  (fun z : ThinPoint k => (D/thinRawDiameter k D ε) • z) '' thinCutCube k D ε

theorem thinEuclidDistance_scale {k : ℕ} {s : ℝ} (hs : 0≤s) (u v : ThinPoint k) :
    thinEuclidDistance (s • u) (s • v)=s*thinEuclidDistance u v := by
  unfold thinEuclidDistance
  simp only [Prod.smul_fst,Prod.smul_snd,PiLp.smul_apply,smul_eq_mul,← mul_sub,mul_pow,
    ← Finset.mul_sum,← mul_add]
  rw [Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq_eq_abs,abs_of_nonneg hs]

theorem domainDistances_scale {k : ℕ} (S : Set (ThinPoint k)) {s : ℝ} (hs : 0<s) :
    domainDistances ((fun z : ThinPoint k => s • z) '' S) =
      (fun x : ℝ => s*x) '' domainDistances S := by
  ext w
  constructor
  · rintro ⟨u,⟨u₀,hu,rfl⟩,v,⟨v₀,hv,rfl⟩,rfl⟩
    exact ⟨thinEuclidDistance u₀ v₀,⟨u₀,hu,v₀,hv,rfl⟩,(thinEuclidDistance_scale hs.le u₀ v₀).symm⟩
  · rintro ⟨t,⟨u,hu,v,hv,rfl⟩,rfl⟩
    exact ⟨s • u,mem_image_of_mem _ hu,s • v,mem_image_of_mem _ hv,(thinEuclidDistance_scale hs.le u v).symm⟩

theorem normalized_thin_domain_exact_diameter (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    sSup (domainDistances (normalizedThinDomain k D ε))=D := by
  have hraw : 0<thinRawDiameter k D ε := hD.trans_le (thinRawDiameter_bounds k hD hε).1
  let s := D/thinRawDiameter k D ε
  have hs : 0<s := div_pos hD hraw
  rw [normalizedThinDomain,domainDistances_scale _ hs]
  have hn : (domainDistances (thinCutCube k D ε)).Nonempty :=
    ⟨_,0,thinCutCube_origin k hD hε,0,thinCutCube_origin k hD hε,rfl⟩
  have hb : BddAbove (domainDistances (thinCutCube k D ε)) := ⟨_,fun t ht => by
    obtain ⟨u,hu,v,hv,rfl⟩ := ht
    exact thinEuclidDistance_upper hD hε hu hv⟩
  have hh := (OrderIso.mulLeft₀ s hs).map_csSup' hn hb
  change s*thinRawDiameter k D ε=
    sSup ((fun x : ℝ=>s*x) '' domainDistances (thinCutCube k D ε)) at hh
  rw [←hh]
  exact div_mul_cancel₀ _ hraw.ne'

end RobinThin
