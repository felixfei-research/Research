import SpanLowerComponents
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace BrownianSpan

def affineLag (A B z : ℝ) := A*z+B

theorem frontier_not_in_either_phase {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit) (pos : Bool)
    {x : Lag} (hx : x∈frontier (spanSet W)) : x∉phaseSet W pos := by
  cases pos
  · have hx' : x∈spanSet W := (span_closed hW).closure_eq ▸ hx.1
    exact not_not_intro hx'
  · exact hx.2

def ServesLag (A B R : ℝ) (C : Set Lag) (z : ℝ) :=
  ∃ y : ℝ, z-R≤y ∧ y<z ∧ ∃ v∈C, (v:ℝ)=affineLag A B y

theorem served_fiber_diameter {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit)
    {A B R : ℝ} (hA : A≠0) (hR : 0≤R) {E : Set ℝ} (pos : Bool) {C : Set Lag}
    (hC : LagComponent (phaseSet W pos) C)
    (hf : ∀ z∈E,∃ v∈frontier (spanSet W),(v:ℝ)=affineLag A B z) :
    EMetric.diam {z∈E | ServesLag A B R C z}≤ENNReal.ofReal R := by
  apply EMetric.diam_le_iff.2
  intro z hz z' hz'
  have hEnd (s : ℝ) (hs : s∈{z∈E | ServesLag A B R C z}) :
      ∃ r : ℝ, s-R≤r ∧ r≤s ∧ affineLag A B r=if 0<A then componentMax C else componentMin C := by
    obtain ⟨y,hy,hys,u,hu,huy⟩ := hs.2
    obtain ⟨v,hv,hvs⟩ := hf s hs.1
    have hNot := frontier_not_in_either_phase hW pos hv
    by_cases hA0 : 0<A
    · have hlt : (u:ℝ)<(v:ℝ) := by rw [huy,hvs]; unfold affineLag; nlinarith only [mul_lt_mul_of_pos_left hys hA0]
      have hu' := component_le_max hu
      have hv' := component_right_of_nonmember hC hu hNot hlt
      rw [huy] at hu'
      rw [hvs] at hv'
      let r := (componentMax C-B)/A
      have hEq : affineLag A B r=componentMax C := by unfold affineLag r; field_simp; ring
      refine ⟨r,?_,?_,by simpa [hA0] using hEq⟩
      · apply hy.trans
        rw [le_div_iff₀ hA0]
        dsimp [affineLag] at hu'
        linarith only [hu']
      · rw [div_le_iff₀ hA0]
        dsimp [affineLag] at hv'
        linarith only [hv']
    · have hAneg : A<0 := lt_of_le_of_ne (le_of_not_gt hA0) hA
      have hlt : (v:ℝ)<(u:ℝ) := by rw [huy,hvs]; unfold affineLag; nlinarith only [mul_lt_mul_of_neg_left hys hAneg]
      have hu' := component_min_le hu
      have hv' := component_left_of_nonmember hC hu hNot hlt
      rw [huy] at hu'
      rw [hvs] at hv'
      let r := (componentMin C-B)/A
      have hEq : affineLag A B r=componentMin C := by unfold affineLag r; field_simp; ring
      refine ⟨r,?_,?_,by simpa [hA0] using hEq⟩
      · apply hy.trans
        rw [le_div_iff_of_neg hAneg]
        dsimp [affineLag] at hu'
        linarith only [hu']
      · rw [div_le_iff_of_neg hAneg]
        dsimp [affineLag] at hv'
        linarith only [hv']
  obtain ⟨r,hr0,hr1,hr⟩ := hEnd z hz
  obtain ⟨r',hr0',hr1',hr'⟩ := hEnd z' hz'
  have he : r=r' := by
    have hh := hr.trans hr'.symm
    unfold affineLag at hh
    exact mul_left_cancel₀ hA (add_right_cancel hh)
  rw [← he] at hr0' hr1'
  rw [edist_dist,Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith,by linarith⟩)

theorem lower_actual_component_count {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit)
    {μ : Measure ℝ} {β R ε A B a b : ℝ} {C₀ : ℝ≥0∞} {E : Set ℝ}
    (hβ : 0<β) (hR : 0≤R) (hε : 0<ε) (hA : A≠0)
    (hC : C₀≠⊤) (hE : MeasurableSet E) (hP : ∀ z∈E,levelPotential μ β z≤C₀)
    (pos : Bool)
    (hf : ∀ z∈E,∃ v∈frontier (spanSet W),(v:ℝ)=affineLag A B z)
    (hserve : ∀ z∈E, ∃ C : HitComponents W pos ε a b, ServesLag A B R C.1.1 z) :
    μ E ≤ ((Nat.card (LocalLongComponents W pos ε a b):ℝ≥0∞)+2)*(C₀*(ENNReal.ofReal R)^β) := by
  classical
  letI := finite_long_components_at_positive hW pos hε
  let T := HitComponents W pos ε a b
  letI : Finite T := inferInstanceAs (Finite {C : LongComponents W pos ε // ∃ x∈C.1, (x:ℝ)∈Ioo a b})
  letI : Fintype T := Fintype.ofFinite T
  let fiber (C : T) := {z∈E | ServesLag A B R C.1.1 z}
  have hCover : E ⊆ ⋃ C : T,fiber C := by
    intro z hz
    obtain ⟨C,hC⟩ := hserve z hz
    exact mem_iUnion.2 ⟨C,hz,hC⟩
  have hD (C : T) : (μ.restrict E) (fiber C)≤C₀*(ENNReal.ofReal R)^β :=
    potential_restricted_set_bound hβ hC ENNReal.ofReal_ne_top hE
      (served_fiber_diameter hW hA hR pos C.1.2.1 hf) hP
  have hb : (μ.restrict E) E=μ E := by rw [Measure.restrict_apply hE,inter_self]
  rw [← hb]
  refine ((measure_mono hCover).trans (measure_iUnion_le fiber)).trans ?_
  calc
    _ ≤ ∑' _ : T,C₀*(ENNReal.ofReal R)^β := ENNReal.tsum_le_tsum hD
    _ = (Nat.card T:ℝ≥0∞)*(C₀*(ENNReal.ofReal R)^β) := by
      simp [tsum_fintype,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ _ := mul_le_mul_right' (by exact_mod_cast at_most_two_components_lost (W:=W) (pos:=pos) (ε:=ε) (a:=a) (b:=b)) _

end BrownianSpan
