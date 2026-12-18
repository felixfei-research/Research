import SylvesterGeometry
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Compactness.Compact

open Set MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace Sylvester

abbrev Sample := Fin 3 → Pt

def generators (z : Sample) : Fin 5 → Pt := ![(0,0),(1,0),z 0,z 1,z 2]

theorem generators_range (z : Sample) :
    Set.range (generators z) = {(0,0),(1,0)} ∪ Set.range z := by
  ext p
  simp only [Set.mem_range,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨0,rfl⟩
    · exact Or.inr ⟨1,rfl⟩
    · exact Or.inr ⟨2,rfl⟩
  · rintro ((rfl|rfl)|⟨i,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · fin_cases i
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩

def H (z : Sample) : Set Pt := convexHull ℝ (Set.range (generators z))

def hullLinear (z : Sample) : (Fin 5 → ℝ) →ₗ[ℝ] Pt :=
  ∑ i, (LinearMap.proj (R:=ℝ) i).smulRight (generators z i)

theorem hullLinear_apply (z : Sample) (w : Fin 5→ℝ) :
    hullLinear z w=∑ i, w i • generators z i := by simp [hullLinear]

theorem H_image (z : Sample) : H z = hullLinear z '' stdSimplex ℝ (Fin 5) := by
  classical
  unfold H
  rw [← convexHull_basis_eq_stdSimplex,LinearMap.image_convexHull,← Set.range_comp]
  congr 1
  ext i
  simp [hullLinear_apply,Function.comp_def]

theorem H_closed (z : Sample) : IsClosed (H z) :=
  (Set.finite_range _).isClosed_convexHull

theorem generator_cont (i : Fin 5) : Continuous (fun z : Sample => generators z i) := by
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_apply (0 : Fin 3)
  · exact continuous_apply (1 : Fin 3)
  · exact continuous_apply (2 : Fin 3)

theorem closed_query (f : Sample → Pt) (hf : Continuous f) :
    IsClosed {z : Sample | f z ∈ H z} := by
  let W := ↥(stdSimplex ℝ (Fin 5))
  let A : Set (Sample × W) := {p | hullLinear p.1 p.2.val = f p.1}
  have hleft : Continuous (fun p : Sample × W => hullLinear p.1 p.2.val) := by
    simp only [hullLinear_apply]
    apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((generator_cont i).comp continuous_fst)
  have hA : IsClosed A := isClosed_eq hleft (hf.comp continuous_fst)
  have hproj : Prod.fst '' A = {z : Sample | f z ∈ H z} := by
    ext z
    rw [mem_setOf_eq,H_image]
    constructor
    · rintro ⟨⟨w,c⟩,hc,rfl⟩
      exact ⟨c.val,c.property,hc⟩
    · rintro ⟨w,hw,hq⟩
      exact ⟨(z,⟨w,hw⟩),hq,rfl⟩
  rw [← hproj]
  exact isClosedMap_fst_of_compactSpace _ hA

def cornerAt (p : Pt) (r : ℝ) (i j : Bool) : Pt :=
  (p.1 + (if i then r else -r),p.2 + (if j then r else -r))

theorem box_of_corners {S : Set Pt} (hS : Convex ℝ S) (p q : Pt) (r : ℝ) (hr : 0<r)
    (hq : dist q p < r) (hc : ∀ i j, cornerAt p r i j ∈ S) : q∈S := by
  have hx : |q.1-p.1|<r := by
    have hd : dist q.1 p.1 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_left _ _
    simpa [Real.dist_eq] using hd.trans_lt hq
  have hy : |q.2-p.2|<r := by
    have hd : dist q.2 p.2 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_right _ _
    simpa [Real.dist_eq] using hd.trans_lt hq
  let a := (q.1-(p.1-r))/(2*r)
  let b := (q.2-(p.2-r))/(2*r)
  have ha : 0≤a := div_nonneg (by linarith [(abs_lt.mp hx).1]) (by positivity)
  have hb : 0≤b := div_nonneg (by linarith [(abs_lt.mp hy).1]) (by positivity)
  have ha' : a≤1 := (div_le_one (by positivity : 0<2*r)).mpr (by linarith [(abs_lt.mp hx).2])
  have hb' : b≤1 := (div_le_one (by positivity : 0<2*r)).mpr (by linarith [(abs_lt.mp hy).2])
  have hcomb (j : Bool) :
      (1-a) • cornerAt p r false j + a • cornerAt p r true j =
        (q.1,p.2 + (if j then r else -r)) := by
    apply Prod.ext
    · simp [cornerAt,a]; field_simp; ring
    · simp [cornerAt]; ring
  have hrow (j : Bool) : (q.1,p.2 + (if j then r else -r))∈S := by
    rw [← hcomb]
    exact hS (hc false j) (hc true j) (by linarith) ha (by ring)
  have hq' : (1-b) • (q.1,p.2-r) + b • (q.1,p.2+r)=q := by
    apply Prod.ext
    · simp; ring
    · simp [b]; field_simp; ring
  rw [← hq']
  apply hS (by simpa [sub_eq_add_neg] using hrow false) (by simpa using hrow true)
    (by linarith) hb (by ring)

def irad (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem isInterior_iff_corners (z : Sample) (i : Fin 3) :
    z i ∈ interior (H z) ↔ ∃ n : ℕ, ∀ b₁ b₂, cornerAt (z i) (irad n) b₁ b₂ ∈ H z := by
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]
  constructor
  · rintro ⟨r,hr,hball⟩
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
    refine ⟨n,fun b₁ b₂ => hball ?_⟩
    change dist (cornerAt (z i) (irad n) b₁ b₂) (z i)<r
    have hpos : (0:ℝ) ≤ irad n := by unfold irad; positivity
    have hd : dist (cornerAt (z i) (irad n) b₁ b₂) (z i) = irad n := by
      cases b₁ <;> cases b₂ <;>
        simp [cornerAt,Prod.dist_eq,Real.dist_eq,abs_of_nonneg hpos,abs_neg,
          show (z i).1 + -irad n -(z i).1 = -irad n by ring,
          show (z i).2 + -irad n -(z i).2 = -irad n by ring]
    rw [hd]
    exact hn
  · rintro ⟨n,hn⟩
    exact ⟨irad n,by unfold irad; positivity,
      fun q hq => box_of_corners (convex_convexHull _ _) (z i) q _ (by unfold irad; positivity) hq hn⟩

def fullEvent : Set Sample := {z | ∀ i, z i ∈ frontier (H z)}

theorem fullEvent_measurable : MeasurableSet fullEvent := by
  have hmem (z : Sample) (i : Fin 3) : z i ∈ H z := by
    apply subset_convexHull
    rw [generators_range]
    exact Or.inr ⟨i,rfl⟩
  have heq : fullEvent = ⋂ i : Fin 3, {z : Sample | z i ∈ interior (H z)}ᶜ := by
    ext z
    simp only [fullEvent,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_compl_iff,frontier,
      (H_closed z).closure_eq,Set.mem_diff,hmem,true_and]
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.compl
  have heq' : {z : Sample | z i ∈ interior (H z)} =
      ⋃ n : ℕ, ⋂ b₁ : Bool, ⋂ b₂ : Bool,
        {z : Sample | cornerAt (z i) (irad n) b₁ b₂ ∈ H z} := by
    ext z
    simp [isInterior_iff_corners]
  rw [heq']
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iInter
  intro b₁
  apply MeasurableSet.iInter
  intro b₂
  refine (closed_query _ ?_).measurableSet
  unfold cornerAt
  fun_prop

#print axioms fullEvent_measurable
end Sylvester
