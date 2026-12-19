import LifshitzPhysicalMarks
open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators NNReal
namespace LifshitzEnergy

lemma original_shifted_gap {ι : Type*}
    {B : Finset ι} {m : ι→ℝ} {S E : ℕ→ℝ} {F₁ F₂ η σ : ℝ} {p : ℕ→ι}
    (h : GoodOrderedSpectrum B m S E F₁ F₂ η σ p) {j : ℕ} (hj : S j≤F₁) :
    S j+σ≤S (j+1) := by
  have hs : 0<σ := h.shift_small.1.trans_lt h.shift_small.2
  have hC : F₁≤F₂ := by linarith [h.cut_gap]
  obtain ⟨hp,he⟩ := h.block_of_low j (hj.trans hC)
  by_cases hA : S (j+1)≤F₂
  · obtain ⟨hq,he'⟩ := h.block_of_low (j+1) hA
    have hsep := h.separated _ hp _ hq (h.distinct_blocks (by omega) (hj.trans hC) hA)
      (he ▸ hj.trans hC) (he' ▸ hA)
    have hOrd := h.shift_mono (Nat.le_succ j)
    rw [he,he'] at hOrd ⊢
    rw [abs_of_nonpos (by linarith)] at hsep
    linarith
  · linarith [h.cut_gap]

theorem original_spectral_cut_mode_mass {ι : Type*}
    {B : Finset ι} {m : ι→ℝ} {S E A : ℕ→ℝ} {F₁ F₂ η σ : ℝ} {p : ℕ→ι}
    (h : GoodOrderedSpectrum B m S E F₁ F₂ η σ p) {j : ℕ} (hj : S j≤F₁)
    {w : ℕ→ℕ→ℝ} (hw : ∀ i k,0≤w i k)
    (hrows : ∀ r i,0≤tailCoefficientMass w r i)
    (hcols : ∀ k,∑ i∈Finset.range (j+1),w i k≤1)
    (hform : ∀ r∈({j,j+1}:Set ℕ),∀ i<r,
      (∑ k∈Finset.range r,S k*w i k)+S r*tailCoefficientMass w r i≤A i)
    (hIMS : ∀ i≤j,A i≤E i) :
    1-(((j:ℝ)+1)+j)*η/σ≤w j j := by
  refine actual_equation21_single_mode (h.shift_small.1.trans_lt h.shift_small.2) hw hrows hcols ?_ ?_ hform ?_
  · intro k hk
    have hg := original_shifted_gap h hj
    linarith [h.shift_mono (Nat.le_of_lt_succ hk)]
  · intro k hk
    have hpre : S (j-1)≤F₁ := (h.shift_mono (Nat.sub_le _ _)).trans hj
    have hS := original_shifted_gap h hpre
    rw [show j-1+1=j by omega] at hS
    linarith [h.shift_mono (show k≤j-1 by omega)]
  · intro i hi
    have hl := (h.shift_mono (Nat.le_of_lt_succ hi)).trans hj
    obtain ⟨_,hm,hupper,_⟩ := actual_minmax_ordered_match h hl
    have he := (h.block_of_low i (hl.trans (by linarith [h.cut_gap,h.shift_small.1,h.shift_small.2]))).2
    linarith [hIMS i (Nat.le_of_lt_succ hi)]

/-- Original physical affine rescaling on coordinate axes. -/
noncomputable def unitCubeCoordinate {d : ℕ} (L : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :=
  (x i+1/2)/L

lemma unit_cube_coordinate_measurable {d : ℕ} (L : ℝ) (i : Fin d) :
    Measurable (unitCubeCoordinate L i) := by
  apply Continuous.measurable
  exact (((EuclideanSpace.proj i).continuous).add continuous_const).div_const _

lemma scaled_coordinate_near {d : ℕ} {L : ℝ} (hL : 0<L)
    (i : Fin d) {x y : EuclideanSpace ℝ (Fin d)} (hxy : dist x y<1) :
    |unitCubeCoordinate L i x-unitCubeCoordinate L i y|≤L⁻¹ := by
  unfold unitCubeCoordinate
  rw [←sub_div,show (x i+(1:ℝ)/2)-(y i+1/2)=x i-y i by ring,abs_div,abs_of_pos hL]
  apply (div_le_iff₀ hL).2
  rw [inv_mul_cancel₀ hL.ne']
  have h := PiLp.norm_apply_le (x-y) i
  change |x i-y i|≤‖x-y‖ at h
  exact h.trans (by simpa [dist_eq_norm] using hxy.le)

theorem true_state_barycentre_and_maximum {ι : Type*} {d : ℕ}
    {B : Finset ι} {m : ι→ℝ} {S E A : ℕ→ℝ} {F₁ F₂ η σ : ℝ} {p : ℕ→ι}
    (h : GoodOrderedSpectrum B m S E F₁ F₂ η σ p) {j : ℕ} (hj : S j≤F₁)
    {w : ℕ→ℕ→ℝ} (hw : ∀ i k,0≤w i k)
    (hrows : ∀ r i,0≤tailCoefficientMass w r i)
    (hcols : ∀ k,∑ i∈Finset.range (j+1),w i k≤1)
    (hform : ∀ r∈({j,j+1}:Set ℕ),∀ i<r,
      (∑ k∈Finset.range r,S k*w i k)+S r*tailCoefficientMass w r i≤A i)
    (hIMS : ∀ i≤j,A i≤E i)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {P : ι→Set (EuclideanSpace ℝ (Fin d))} {u χ τ : (EuclideanSpace ℝ (Fin d))→ℝ}
    (hP : MeasurableSet (P (p j))) (hU : MemLp u 2 μ) (hT : MemLp τ 2 μ)
    (hχU : MemLp (fun x=>χ x*u x) 2 μ) (hχ : ∀ x,|χ x|≤1) (hχP : ∀ x∉P (p j),χ x=0)
    (hu : (∫ x,(u x)^2 ∂μ)=1) (hτ : (∫ x,(τ x)^2 ∂μ)=1)
    (hW : w j j=(∫ x,χ x*u x*τ x ∂μ)^2)
    {L : ℝ} (hL : 0<L) {z : Fin d→ℝ} {b C M : ℝ}
    (hz : ∀ i,z i∈Icc (0:ℝ) 1) (hb : 0≤b)
    (hCoord : ∀ i,∀ᵐ x ∂μ,unitCubeCoordinate L i x∈Icc (0:ℝ) 1)
    (hBlock : ∀ i,∀ x∈P (p j),|unitCubeCoordinate L i x-z i|≤b)
    (hBound : (((j:ℝ)+1)+j)*η/σ≤M)
    (hC : 0≤C) (hSmall : C*M*μ.real univ<1) :
    (∀ i,|barycentreCoord μ u (unitCubeCoordinate L i)-z i|≤b+M) ∧
    (∀ x₀, (∀ x,(u x)^2≤(u x₀)^2) →
      (u x₀)^2≤C*(∫ x in ball x₀ 1,(u x)^2 ∂μ) →
      ∀ i,|unitCubeCoordinate L i x₀-z i|≤b+L⁻¹) := by
  have hProj := original_spectral_cut_mode_mass h hj hw hrows hcols hform hIMS
  rw [hW] at hProj
  have hMass := (actual_block_exterior_mass μ hP hU hT hχU hχ hχP hu hτ hProj).trans hBound
  refine ⟨fun i=>actual_barycentre_near_block μ hP hU (unit_cube_coordinate_measurable L i) hu
    (hz i) hb (hCoord i) (hBlock i) hMass,?_⟩
  intro x₀ hmax hEll i
  obtain ⟨x,hx,hclose⟩ := actual_maximum_near_block μ hU hmax hu hC hSmall hEll hMass
  have hLoc := scaled_coordinate_near hL i (by simpa [dist_comm] using hclose : dist x₀ x<1)
  exact (abs_sub_le _ (unitCubeCoordinate L i x) _).trans ((add_le_add hLoc (hBlock i x hx)).trans_eq (add_comm _ _))

end LifshitzEnergy
