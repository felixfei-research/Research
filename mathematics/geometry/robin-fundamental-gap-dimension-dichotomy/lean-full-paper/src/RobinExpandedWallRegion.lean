import RobinWeightedWallDerivative
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace Pointwise
namespace RobinFull
variable {dim : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 650000
def expandedWallSet (L : ι→Point dim→L[ℝ]ℝ) (b v : ι→ℝ) (t : ℝ) : Set (Point dim) :=
  {z | ∀ j,L j z<b j+max t 0*v j}
theorem expanded_wall_open (L : ι→Point dim→L[ℝ]ℝ) (b v : ι→ℝ) (t : ℝ) :
    IsOpen (expandedWallSet L b v t) := by
  rw [show expandedWallSet L b v t=⋂ j,{z | L j z<b j+max t 0*v j} by ext z; simp [expandedWallSet]]
  exact isOpen_iInter_of_finite fun j=>isOpen_lt (L j).continuous continuous_const
theorem expanded_wall_convex (L : ι→Point dim→L[ℝ]ℝ) (b v : ι→ℝ) (t : ℝ) :
    Convex ℝ (expandedWallSet L b v t) := by
  intro x hx y hy a c ha hc hac
  intro j
  change L j (a•x+c•y)<_
  simp only [map_add,map_smul,smul_eq_mul]
  have h1:=hx j
  have h2:=hy j
  rcases ha.eq_or_lt with rfl|hap
  · simp at hac
    subst c
    simpa using h2
  · have H:=mul_lt_mul_of_pos_left h1 hap
    have H':=mul_le_mul_of_nonneg_left h2.le hc
    have H'' := add_lt_add_of_lt_of_le H H'
    rw [←add_mul,hac,one_mul] at H''
    exact H''
theorem expanded_wall_origin (L : ι→Point dim→L[ℝ]ℝ) (b v : ι→ℝ)
    (hb : ∀ j,0<b j) (hv : ∀ j,0≤v j) (t : ℝ) :
    (0:Point dim)∈expandedWallSet L b v t := by
  intro j
  rw [map_zero]
  exact (hb j).trans_le (le_add_of_nonneg_right (mul_nonneg (le_max_right t 0) (hv j)))
theorem expanded_wall_subset_scaled (K : Region dim) (L : ι→Point dim→L[ℝ]ℝ)
    (b v : ι→ℝ) (hb : ∀ j,0<b j) (hK : K.carrier={z | ∀ j,L j z<b j})
    (t : ℝ) :
    expandedWallSet L b v t⊆
      let M:=max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j=>v j/b j))
      (1+max t 0*M)•K.carrier := by
  let M:=max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j=>v j/b j))
  have hM : 0≤M:=le_max_left _ _
  have hs : 0<1+max t 0*M:=by positivity
  intro z hz
  change z∈(1+max t 0*M)•K.carrier
  refine ⟨(1+max t 0*M)⁻¹•z,?_,?_⟩
  · rw [hK]
    intro j
    change L j ((1+max t 0*M)⁻¹•z)<b j
    rw [map_smul,smul_eq_mul,←div_eq_inv_mul,div_lt_iff₀ hs]
    have hM' : v j≤M*b j := (div_le_iff₀ (hb j)).mp
      ((Finset.le_sup' (fun i=>v i/b i) (Finset.mem_univ j)).trans (le_max_right _ _))
    have H := (hz j).trans_le (add_le_add_left (mul_le_mul_of_nonneg_left hM' (le_max_right t 0)) _)
    linarith
  · change (1+max t 0*M)•((1+max t 0*M)⁻¹•z)=z
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
def expandedWallRegion (K : Region dim) (L : ι→Point dim→L[ℝ]ℝ)
    (b v : ι→ℝ) (hb : ∀ j,0<b j) (hv : ∀ j,0≤v j)
    (hK : K.carrier={z | ∀ j,L j z<b j}) (t : ℝ) : Region dim :=
  ⟨expandedWallSet L b v t,expanded_wall_open L b v t,
    (by
      let M:=max 0 (Finset.univ.sup' Finset.univ_nonempty (fun j=>v j/b j))
      have hM : 0≤M:=le_max_left _ _
      have hs : 0<1+max t 0*M:=by positivity
      exact (scaledRegion K (1+max t 0*M) hs).bounded.subset (expanded_wall_subset_scaled K L b v hb hK t)),
    expanded_wall_convex L b v t,⟨0,expanded_wall_origin L b v hb hv t⟩⟩
#print axioms expanded_wall_open
#print axioms expanded_wall_convex
#print axioms expanded_wall_origin
#print axioms expanded_wall_subset_scaled
end RobinFull
