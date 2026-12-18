import SylvesterFixedApex

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle

abbrev TwoLabels (k j : ℕ) := (Fin k → Plane) × (Fin j → Plane)
abbrev Coupled (k j : ℕ) := Plane × TwoLabels k j

private def apexVertices {k j : ℕ} (q : Coupled k j) :
    (Fin 3 ⊕ (Fin k ⊕ Fin j)) → Plane :=
  Sum.elim (fun i => if i=0 then (0,0) else if i=1 then (1,0) else q.1)
    (Sum.elim q.2.1 q.2.2)

private theorem apexVertices_range {k j : ℕ} (q : Coupled k j) :
    range (apexVertices q) = (range q.2.1 ∪ range q.2.2) ∪ {(0,0),(1,0),q.1} := by
  ext p
  constructor
  · rintro ⟨i|(i|i), rfl⟩
    · fin_cases i <;> simp [apexVertices]
    · exact Or.inl (Or.inl ⟨i,rfl⟩)
    · exact Or.inl (Or.inr ⟨i,rfl⟩)
  · rintro ((⟨i,rfl⟩|⟨i,rfl⟩)|hp)
    · exact ⟨Sum.inr (Sum.inl i),rfl⟩
    · exact ⟨Sum.inr (Sum.inr i),rfl⟩
    · rcases (show p=(0,0) ∨ p=(1,0) ∨ p=q.1 by
        simpa only [mem_insert_iff,mem_singleton_iff] using hp) with rfl|rfl|rfl
      · exact ⟨Sum.inl 0, by norm_num [apexVertices]⟩
      · exact ⟨Sum.inl 1, by norm_num [apexVertices]⟩
      · exact ⟨Sum.inl 2, by simp only [apexVertices,Sum.elim_inl, if_neg (by decide : (2 : Fin 3) ≠ 0), if_neg (by decide : (2 : Fin 3) ≠ 1)]⟩

private theorem apexVertices_cont {k j : ℕ} :
    ∀ i, Continuous fun q : Coupled k j => apexVertices q i := by
  rintro (i|(i|i))
  · fin_cases i <;> simp only [apexVertices, Sum.elim_inl] <;>
      first | exact continuous_const | exact continuous_fst | (norm_num; fun_prop)
  · exact (continuous_apply i).comp continuous_snd.fst
  · exact (continuous_apply i).comp continuous_snd.snd

def apexAllSuccess {k j : ℕ} : Set (Coupled k j) :=
  {q | ∀ i, apexVertices q i ∈ frontier (convexHull ℝ (range (apexVertices q)))}

theorem apexAllSuccess_measurable (k j : ℕ) : MeasurableSet (apexAllSuccess (k:=k) (j:=j)) := by
  have E : apexAllSuccess (k:=k) (j:=j) =
      ⋂ i, {q : Coupled k j | apexVertices q i ∈ interior (convexHull ℝ (range (apexVertices q)))}ᶜ := by
    ext q
    simp only [apexAllSuccess, mem_setOf_eq, mem_iInter, mem_compl_iff]
    refine ⟨fun h i => (h i).2, fun h i => ⟨?_,h i⟩⟩
    exact subset_closure (subset_convexHull ℝ _ ⟨i,rfl⟩)
  rw [E]
  exact MeasurableSet.iInter fun i => (movingInterior_measurable _ _ (apexVertices_cont i)
    apexVertices_cont).compl

def chosenApexEvent (k j : ℕ) (K : Set Plane) : Set (Coupled k j) :=
  {q | 0 < q.1.2 ∧
    (∀ i, let p := q.2.1 i; p ∈ K ∧ 0<p.2 ∧ p.2<q.1.2 ∧ p.1*q.1.2 < q.1.1*p.2) ∧
    (∀ i, let p := q.2.2 i; p ∈ K ∧ 0<p.2 ∧ p.2<q.1.2 ∧ q.1.2+(q.1.1-1)*p.2 < p.1*q.1.2) ∧
    q ∈ apexAllSuccess }

theorem chosenApexEvent_measurable (k j : ℕ) (K : Set Plane) (hK : MeasurableSet K) :
    MeasurableSet (chosenApexEvent k j K) := by
  let left (i : Fin k) (q : Coupled k j) := q.2.1 i
  let right (i : Fin j) (q : Coupled k j) := q.2.2 i
  have hl (i : Fin k) : Continuous (left i) := (continuous_apply i).comp continuous_snd.fst
  have hr (i : Fin j) : Continuous (right i) := (continuous_apply i).comp continuous_snd.snd
  have hEq : chosenApexEvent k j K = ({q : Coupled k j | 0 < q.1.2} ∩
    ((⋂ i, left i ⁻¹' K ∩ ({q | 0 < (left i q).2} ∩
      ({q | (left i q).2 < q.1.2} ∩ {q | (left i q).1*q.1.2 < q.1.1*(left i q).2}))) ∩
     ((⋂ i, right i ⁻¹' K ∩ ({q | 0 < (right i q).2} ∩
      ({q | (right i q).2 < q.1.2} ∩ {q | q.1.2+(q.1.1-1)*(right i q).2 < (right i q).1*q.1.2}))) ∩
      apexAllSuccess))) := by
    ext q
    simp [chosenApexEvent, left, right]
  rw [hEq]
  exact (isOpen_lt continuous_const continuous_fst.snd).measurableSet.inter
    ((MeasurableSet.iInter fun i => (hK.preimage (hl i).measurable).inter
      ((isOpen_lt continuous_const (hl i).snd).measurableSet.inter
      ((isOpen_lt (hl i).snd continuous_fst.snd).measurableSet.inter
      (isOpen_lt ((hl i).fst.mul continuous_fst.snd) (continuous_fst.fst.mul (hl i).snd)).measurableSet))).inter
    ((MeasurableSet.iInter fun i => (hK.preimage (hr i).measurable).inter
      ((isOpen_lt continuous_const (hr i).snd).measurableSet.inter
      ((isOpen_lt (hr i).snd continuous_fst.snd).measurableSet.inter
      (isOpen_lt (continuous_fst.snd.add ((continuous_fst.fst.sub continuous_const).mul (hr i).snd))
        ((hr i).fst.mul continuous_fst.snd)).measurableSet))).inter (apexAllSuccess_measurable k j)))

theorem floor_frontier_of_height (a z : ℝ) (hz : 0 < z) {S : Set Plane}
    (hS : S ⊆ cylinder z) :
    {(0,0),(1,0)} ⊆ frontier (convexHull ℝ (S ∪ {(0,0),(1,0),(a*z,z)})) := by
  have hHull : convexHull ℝ (S ∪ {(0,0),(1,0),(a*z,z)}) ⊆ cylinder z := by
    apply convexHull_min _ (cylinder_convex z)
    rintro p (hp|hp)
    · exact hS hp
    · rcases (show p=(0,0) ∨ p=(1,0) ∨ p=(a*z,z) by
        simpa only [mem_insert_iff,mem_singleton_iff] using hp) with rfl|rfl|rfl
      · exact ⟨le_rfl,hz.le⟩
      · exact ⟨le_rfl,hz.le⟩
      · exact ⟨hz.le,le_rfl⟩
  intro p hp
  have hpz : p.2=0 := by
    rcases (show p=(0,0) ∨ p=(1,0) by simpa only [mem_insert_iff,mem_singleton_iff] using hp) with rfl|rfl <;> rfl
  refine ⟨subset_closure (subset_convexHull ℝ _ (Or.inr (by simp_all only [mem_insert_iff,mem_singleton_iff]; tauto))), ?_⟩
  intro hi
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let q : P2 := (p.1,-(ε/2))
  have hq : q ∈ Metric.ball p ε := by
    change dist q p < ε
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨by simp [q,hε],by simp [q,hpz,Real.dist_eq,abs_of_nonneg hε.le]; linarith⟩
  have hn := (hHull (hb hq)).1
  change 0 ≤ -(ε/2) at hn
  linarith

theorem chosenApexEvent_section (k j : ℕ) (K : Set Plane) (p : Plane) (hp : 0 < p.2) :
    Prod.mk p ⁻¹' chosenApexEvent k j K = fixedLabelEvent k j K (p.1/p.2) p.2 := by
  ext q
  have ha : p.1 / p.2 * p.2 = p.1 := div_mul_cancel₀ _ hp.ne'
  have hL (y : Plane) : (y ∈ K ∧ 0 < y.2 ∧ y.2 < p.2 ∧ y.1*p.2 < p.1*y.2) ↔
      y ∈ leftCap K (p.1/p.2) p.2 := by
    change _ ↔ (y ∈ K ∧ (0<y.2 ∧ y.2<p.2)) ∧ y.1 < p.1/p.2*y.2
    rw [div_mul_eq_mul_div, lt_div_iff₀ hp]
    tauto
  have hR (y : Plane) : (y ∈ K ∧ 0 < y.2 ∧ y.2 < p.2 ∧ p.2+(p.1-1)*y.2 < y.1*p.2) ↔
      y ∈ rightCap K (p.1/p.2) p.2 := by
    change _ ↔ (y ∈ K ∧ (0<y.2 ∧ y.2<p.2)) ∧ 1+(p.1/p.2-1/p.2)*y.2 < y.1
    have hh : 1+(p.1/p.2-1/p.2)*y.2 = (p.2+(p.1-1)*y.2)/p.2 := by field_simp <;> ring
    rw [hh,div_lt_iff₀ hp]
    tauto
  have hGeom (hl : ∀ i, q.1 i ∈ leftCap K (p.1/p.2) p.2)
      (hr : ∀ i, q.2 i ∈ rightCap K (p.1/p.2) p.2) :
      (p,q) ∈ apexAllSuccess ↔
      insert p (range q.1 ∪ range q.2) ⊆
        frontier (convexHull ℝ ((range q.1 ∪ range q.2) ∪ {(0,0),(1,0),p})) := by
    simp only [apexAllSuccess,mem_setOf_eq, ← range_subset_iff, apexVertices_range]
    have hS : range q.1 ∪ range q.2 ⊆ cylinder p.2 := by
      rintro y (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨(hl i).1.2.1.le,(hl i).1.2.2.le⟩
      · exact ⟨(hr i).1.2.1.le,(hr i).1.2.2.le⟩
    have hf := floor_frontier_of_height (p.1/p.2) p.2 hp hS
    rw [ha] at hf
    constructor
    · intro h y hy
      apply h
      rcases hy with hy|hy
      · rw [hy]
        simp
      · exact Or.inl hy
    · intro h y hy
      rcases hy with hy|hy
      · exact h (Or.inr hy)
      · rcases (show y=(0,0) ∨ y=(1,0) ∨ y=p by
          simpa only [mem_insert_iff,mem_singleton_iff] using hy) with rfl|rfl|hy
        · exact hf (by simp)
        · exact hf (by simp)
        · rw [hy]
          exact h (by simp)
  simp only [mem_preimage,chosenApexEvent,mem_setOf_eq, hp,true_and,hL,hR,
    fixedLabelEvent,ha,Prod.mk.eta]
  refine ⟨fun ⟨hl,hr,hs⟩ => ⟨hl,hr,(hGeom hl hr).1 hs⟩,
    fun ⟨hl,hr,hs⟩ => ⟨hl,hr,(hGeom hl hr).2 hs⟩⟩


theorem chosenApexEvent_mass (k j : ℕ) (K : Set Plane) (hK : MeasurableSet K) :
    (volume.restrict K).prod ((massLaw k K).prod (massLaw j K)) (chosenApexEvent k j K) =
      ∫⁻ p : Plane, (if 0 < p.2 then
        massSuccess k (leftCap K (p.1/p.2) p.2) (0,0) p *
        massSuccess j (rightCap K (p.1/p.2) p.2) (1,0) p else 0) ∂(volume.restrict K) := by
  letI : SigmaFinite (massLaw k K) := by unfold massLaw; infer_instance
  letI : SigmaFinite (massLaw j K) := by unfold massLaw; infer_instance
  rw [Measure.prod_apply (chosenApexEvent_measurable k j K hK)]
  apply lintegral_congr
  intro p
  by_cases hp : 0 < p.2
  · rw [if_pos hp,chosenApexEvent_section k j K p hp,
      fixedLabelEvent_mass k j K hK _ _ hp]
    have h : (p.1/p.2*p.2,p.2) = p := Prod.ext (div_mul_cancel₀ _ hp.ne') rfl
    rw [h]
  · rw [if_neg hp]
    have he : Prod.mk p ⁻¹' chosenApexEvent k j K = ∅ := by
      ext q; simp [chosenApexEvent,hp]
    rw [he,measure_empty]

end SylvesterTriangle
