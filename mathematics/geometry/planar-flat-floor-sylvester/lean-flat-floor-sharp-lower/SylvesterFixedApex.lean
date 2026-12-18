import SylvesterHighest

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle

def massLaw (m : ℕ) (K : Set Plane) : Measure (Fin m → Plane) :=
  Measure.pi fun _ => volume.restrict K

def massSuccess (m : ℕ) (K : Set Plane) (A B : Plane) : ℝ≥0∞ :=
  massLaw m K (success A B)

def leftCap (K : Set Plane) (a z : ℝ) :=
  (K ∩ {p | 0 < p.2 ∧ p.2 < z}) ∩ openLeft a

def rightCap (K : Set Plane) (a z : ℝ) :=
  (K ∩ {p | 0 < p.2 ∧ p.2 < z}) ∩ openRight a z

private theorem cap_measurable {K : Set Plane} (hK : MeasurableSet K) (a z : ℝ) :
    MeasurableSet (leftCap K a z) ∧ MeasurableSet (rightCap K a z) := by
  have h : MeasurableSet {p : Plane | 0 < p.2 ∧ p.2 < z} := ((isOpen_lt continuous_const (continuous_snd : Continuous (Prod.snd : Plane → ℝ))).inter
    (isOpen_lt continuous_snd continuous_const)).measurableSet
  exact ⟨(hK.inter h).inter (openLeft_isOpen a).measurableSet,
    (hK.inter h).inter (openRight_isOpen a z).measurableSet⟩

theorem strict_sides_disjoint (a z : ℝ) (hz : 0 < z) {p : P2} (hp : p.2 < z)
    (hl : p ∈ openLeft a) (hr : p ∈ openRight a z) : False := by
  change p.1 < a*p.2 at hl
  change 1+(a-1/z)*p.2 < p.1 at hr
  have hup := mul_le_mul_of_nonneg_left hp.le (show 0 ≤ 1/z by positivity)
  have E : (1/z)*z=1 := by field_simp
  nlinarith

def fixedLabelEvent (k j : ℕ) (K : Set Plane) (a z : ℝ) :
    Set ((Fin k → Plane) × (Fin j → Plane)) :=
  { q | (∀ i, q.1 i ∈ leftCap K a z) ∧ (∀ i, q.2 i ∈ rightCap K a z) ∧
      insert (a*z,z) (range q.1 ∪ range q.2) ⊆
        frontier (convexHull ℝ ((range q.1 ∪ range q.2) ∪ {(0,0),(1,0),(a*z,z)})) }

theorem fixedLabelEvent_eq (k j : ℕ) (K : Set Plane) (a z : ℝ) (hz : 0 < z) :
    fixedLabelEvent k j K a z =
      ((univ.pi fun _ : Fin k => leftCap K a z) ∩ success (0,0) (a*z,z)) ×ˢ
      ((univ.pi fun _ : Fin j => rightCap K a z) ∩ success (1,0) (a*z,z)) := by
  ext q
  have hfr (hL : ∀ i, q.1 i ∈ leftCap K a z) (hR : ∀ i, q.2 i ∈ rightCap K a z) :
      insert (a*z,z) (range q.1 ∪ range q.2) ⊆
        frontier (convexHull ℝ ((range q.1 ∪ range q.2) ∪ {(0,0),(1,0),(a*z,z)})) ↔
      q.1 ∈ success (0,0) (a*z,z) ∧ q.2 ∈ success (1,0) (a*z,z) := by
    have hUl : range q.1 ⊆ cylinder z ∩ openLeft a := by
      rintro p ⟨i,rfl⟩
      exact ⟨⟨(hL i).1.2.1.le,(hL i).1.2.2.le⟩,(hL i).2⟩
    have hVr : range q.2 ⊆ cylinder z ∩ openRight a z := by
      rintro p ⟨i,rfl⟩
      exact ⟨⟨(hR i).1.2.1.le,(hR i).1.2.2.le⟩,(hR i).2⟩
    have hGeom := highest_split_pointwise a z hz (range q.1) (range q.2) hUl hVr
    have ha := apex_frontier a z hz (range q.1 ∪ range q.2)
      (union_subset (fun _ h => (hUl h).1) (fun _ h => (hVr h).1))
    dsimp only at hGeom
    rw [insert_subset_iff, and_iff_right ha, hGeom]
    simp only [success, mem_setOf_eq, range_subset_iff, leftHull, rightHull, union_comm]
  change (_ ∧ _ ∧ _) ↔ _
  simp only [mem_prod,mem_inter_iff,mem_pi,mem_univ, true_implies]
  constructor
  · rintro ⟨hL,hR,h⟩
    exact ⟨⟨hL,((hfr hL hR).mp h).1⟩,⟨hR,((hfr hL hR).mp h).2⟩⟩
  · rintro ⟨⟨hL,hl⟩,⟨hR,hr⟩⟩
    exact ⟨hL,hR,(hfr hL hR).mpr ⟨hl,hr⟩⟩

theorem fixedLabelEvent_mass (k j : ℕ) (K : Set Plane) (hK : MeasurableSet K)
    (a z : ℝ) (hz : 0 < z) :
    (massLaw k K).prod (massLaw j K) (fixedLabelEvent k j K a z) =
      massSuccess k (leftCap K a z) (0,0) (a*z,z) *
      massSuccess j (rightCap K a z) (1,0) (a*z,z) := by
  letI : SigmaFinite (massLaw j K) := by unfold massLaw; infer_instance
  have hmeas := cap_measurable hK a z
  have hC {m : ℕ} {C : Set Plane} (hCK : C ⊆ K) (hC : MeasurableSet C) (A B : Plane) :
      massLaw m K ((univ.pi fun _ : Fin m => C) ∩ success A B) = massSuccess m C A B := by
    have he : (massLaw m K).restrict (univ.pi fun _ : Fin m => C) = massLaw m C := by
      unfold massLaw
      rw [Measure.restrict_pi_pi]
      congr 1
      funext i
      rw [Measure.restrict_restrict hC,inter_eq_left.mpr hCK]
    rw [← inter_comm,← Measure.restrict_apply (success_measurable A B), he]
    rfl
  rw [fixedLabelEvent_eq k j K a z hz, Measure.prod_prod,
    hC (show leftCap K a z ⊆ K from fun _ h => h.1.1) hmeas.1,
    hC (show rightCap K a z ⊆ K from fun _ h => h.1.1) hmeas.2]

end SylvesterTriangle
