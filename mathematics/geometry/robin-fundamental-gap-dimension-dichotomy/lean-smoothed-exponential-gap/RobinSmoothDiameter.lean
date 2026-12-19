import RobinSmoothRegular

open Set Filter Topology
open scoped BigOperators

noncomputable section
namespace RobinSmoothing
open RobinThin

def smoothedDiameter (k : ℕ) (D ε : ℝ) (n : ℕ) : ℝ :=
  sSup (domainDistances (approximant k D ε n))

def normalizedSmoothDomain (k : ℕ) (D ε : ℝ) (n : ℕ) : Set (ThinPoint k) :=
  (fun x : ThinPoint k => (D/smoothedDiameter k D ε n) • x) '' approximant k D ε n

theorem domainDistances_mono {k : ℕ} {S T : Set (ThinPoint k)} (h : S⊆T) :
    domainDistances S ⊆ domainDistances T := by
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact ⟨u,h hu,v,h hv,rfl⟩

theorem raw_distance_bounds (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    (domainDistances (thinCutCube k D ε)).Nonempty ∧
      BddAbove (domainDistances (thinCutCube k D ε)) := by
  refine ⟨⟨_,0,thinCutCube_origin k hD hε,0,thinCutCube_origin k hD hε,rfl⟩,⟨Real.sqrt (D^2+4*(k+2)*ε^2),?_⟩⟩
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact thinEuclidDistance_upper hD hε hu hv

theorem smooth_distance_bounds (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (n : ℕ) :
    (domainDistances (approximant k D ε n)).Nonempty ∧
      BddAbove (domainDistances (approximant k D ε n)) :=
  ⟨⟨_,0,approximant_at_origin k hD hε n,0,approximant_at_origin k hD hε n,rfl⟩,
    (raw_distance_bounds k hD hε).2.mono
      (domainDistances_mono (approximant_sandwich k hD hε n).2)⟩

theorem smooth_diameter_squeeze (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (n : ℕ) :
    shrink n * thinRawDiameter k D ε ≤ smoothedDiameter k D ε n ∧
    smoothedDiameter k D ε n ≤ thinRawDiameter k D ε := by
  have hsh := (shrink_range n).1
  have h := approximant_sandwich k hD hε n
  have hr := raw_distance_bounds k hD hε
  have hs := smooth_distance_bounds k hD hε n
  have hscaled := domainDistances_scale (thinCutCube k D ε) hsh
  have hL := csSup_le_csSup hs.2
    (show (domainDistances ((fun x : ThinPoint k => shrink n • x) '' thinCutCube k D ε)).Nonempty
      from hscaled ▸ hr.1.image _) (domainDistances_mono h.1)
  rw [hscaled] at hL
  have he := (OrderIso.mulLeft₀ (shrink n) hsh).map_csSup' hr.1 hr.2
  change shrink n * thinRawDiameter k D ε =
    sSup ((fun x : ℝ => shrink n*x) '' domainDistances (thinCutCube k D ε)) at he
  exact ⟨he ▸ hL, csSup_le_csSup hr.2 hs.1 (domainDistances_mono h.2)⟩

theorem smoothed_diameter_positive (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (n : ℕ) :
    0<smoothedDiameter k D ε n :=
  (mul_pos (shrink_range n).1 (hD.trans_le (thinRawDiameter_bounds k hD hε).1)).trans_le
    (smooth_diameter_squeeze k hD hε n).1

theorem smoothed_diameter_tendsto (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    Tendsto (smoothedDiameter k D ε) atTop (𝓝 (thinRawDiameter k D ε)) := by
  have h1 := shrink_tendsto.mul_const (thinRawDiameter k D ε)
  rw [one_mul] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun n => (smooth_diameter_squeeze k hD hε n).1) (fun n => (smooth_diameter_squeeze k hD hε n).2)

theorem normalized_smooth_diameter_exact (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (n : ℕ) :
    sSup (domainDistances (normalizedSmoothDomain k D ε n))=D := by
  have hd := smoothed_diameter_positive k hD hε n
  let s := D/smoothedDiameter k D ε n
  have hs : 0<s := div_pos hD hd
  rw [normalizedSmoothDomain,domainDistances_scale _ hs]
  have hh := (OrderIso.mulLeft₀ s hs).map_csSup' (smooth_distance_bounds k hD hε n).1
    (smooth_distance_bounds k hD hε n).2
  change s*smoothedDiameter k D ε n =
    sSup ((fun x : ℝ => s*x) '' domainDistances (approximant k D ε n)) at hh
  rw [←hh]
  exact div_mul_cancel₀ _ hd.ne'

theorem normalization_factor_limit (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    Tendsto (fun n => D/smoothedDiameter k D ε n) atTop (𝓝 (D/thinRawDiameter k D ε)) :=
  tendsto_const_nhds.div (smoothed_diameter_tendsto k hD hε)
    (hD.trans_le (thinRawDiameter_bounds k hD hε).1).ne'

end RobinSmoothing
