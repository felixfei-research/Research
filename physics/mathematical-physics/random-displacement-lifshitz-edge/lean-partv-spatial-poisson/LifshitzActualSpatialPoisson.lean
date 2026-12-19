import LifshitzSpatialTransfer
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators NNReal
namespace LifshitzEnergy

abbrev RDLocation (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure RDModeInputs {d : ℕ} (S E : ℕ→ℝ) (j : ℕ)
    (μ : Measure (RDLocation d)) (u : RDLocation d→ℝ) (xmax : RDLocation d)
    (P : Set (RDLocation d)) (z : Fin d→ℝ) (L width M δ : ℝ) where
  spectralWeight : ℕ→ℕ→ℝ
  formEnergy : ℕ→ℝ
  weight_nonneg : ∀ i k,0≤spectralWeight i k
  row_budget : ∀ r i,0≤tailCoefficientMass spectralWeight r i
  bessel : ∀ k,∑ i∈Finset.range (j+1),spectralWeight i k≤1
  spectral_form_cut : ∀ r∈({j,j+1}:Set ℕ),∀ i<r,
    (∑ k∈Finset.range r,S k*spectralWeight i k)+S r*tailCoefficientMass spectralWeight r i≤formEnergy i
  ims_form : ∀ i≤j,formEnergy i≤E i
  χ : RDLocation d→ℝ
  τ : RDLocation d→ℝ
  measurable_block : MeasurableSet P
  square_integrable : MemLp u 2 μ
  τ_square_integrable : MemLp τ 2 μ
  localized_square_integrable : MemLp (fun x=>χ x*u x) 2 μ
  χ_contracts : ∀ x,|χ x|≤1
  χ_supported : ∀ x∉P,χ x=0
  u_normalized : (∫ x,(u x)^2 ∂μ)=1
  τ_normalized : (∫ x,(τ x)^2 ∂μ)=1
  diagonal_overlap : spectralWeight j j=(∫ x,χ x*u x*τ x ∂μ)^2
  centre_in_cube : ∀ i,z i∈Icc (0:ℝ) 1
  width_nonneg : 0≤width
  coordinate_domain : ∀ i,∀ᵐ x ∂μ,unitCubeCoordinate L i x∈Icc (0:ℝ) 1
  block_coordinate : ∀ i,∀ x∈P,|unitCubeCoordinate L i x-z i|≤width
  max_is_global : ∀ x,(u x)^2≤(u xmax)^2
  local_constant : ℝ
  local_constant_nonnegative : 0≤local_constant
  local_small : local_constant*M*μ.real univ<1
  elliptic_ball : (u xmax)^2≤local_constant*(∫ x in Metric.ball xmax 1,(u x)^2 ∂μ)
  budget_barycentre : width+M≤δ
  budget_maximum : width+L⁻¹≤δ

lemma spatial_box_real_volume {d : ℕ} {lo hi : Fin d→ℝ} (h : ∀ i,lo i≤hi i) :
    (volume : Measure (Fin d→ℝ)).real (spatialBox lo hi)=∏ i, (hi i-lo i) := by
  have he : spatialBox lo hi=Set.pi univ (fun i=>Ioc (lo i) (hi i)) := by
    ext x; simp [spatialBox]
  rw [he]
  exact Real.volume_pi_Ioc_toReal h

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def actualRDBarycentres {d : ℕ} (ν : ℕ→Measure (RDLocation d))
    (u : ℕ→Ω→ℕ→RDLocation d→ℝ) (L : ℕ→ℝ) :
    ℕ→Ω→ℕ→Fin d→ℝ := fun n ω j i=>barycentreCoord (ν n) (u n ω j) (unitCubeCoordinate (L n) i)

noncomputable def actualRDMaxima {d : ℕ} (xmax : ℕ→Ω→ℕ→RDLocation d) (L : ℕ→ℝ) :
    ℕ→Ω→ℕ→Fin d→ℝ := fun n ω j i=>unitCubeCoordinate (L n) i (xmax n ω j)

set_option maxHeartbeats 950000 in
theorem actual_lifshitz_partV_spatial_poisson {ι κ : Type*} {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℕ→Finset ι)
    (m : ℕ→ι→Ω→ℝ) (shifted E : ℕ→Ω→ℕ→ℝ)
    (src : ℕ→Ω→ℕ→ι) (G : ℕ→Set Ω)
    (hG : ∀ n,MeasurableSet (G n))
    (hGprob : Tendsto (fun n=>μ.real (G n)ᶜ) atTop (𝓝 0))
    (F₁ F₂ η σ δ : ℕ→ℝ)
    (hGood : ∀ n,∀ ω∈G n, GoodOrderedSpectrum (B n) (fun p=>m n p ω)
      (shifted n ω) (E n ω) (F₁ n) (F₂ n) (η n) (σ n) (src n ω))
    (N : ℝ→ℝ) (V : ℕ→ℝ) (hN : Monotone N) (hV : ∀ n,0≤V n)
    (hC : Tendsto (fun n=>unfolded N (V n) (F₁ n)) atTop atTop)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hMod : ∀ n,∀ e≤F₁ n,V n*(N (e+2*σ n)-N (e-2*σ n))≤δ n)
    (hm : ∀ n p,Measurable (m n p)) (hE : ∀ n j,Measurable (fun ω=>E n ω j))
    (hLocal : ∀ n ω y,{j | unfolded N (V n) (E n ω j)≤y}.Finite)
    (hIndep : ∀ n,iIndepFun (m n) μ)
    (hQ : ∀ x>0,Tendsto (fun n=>unfolded N (V n) (physicalQuantile N (V n) x)) atTop (𝓝 x))
    (hB : ∀ y>0,Tendsto (fun n=>∑ i∈B n,blockCutProb μ (m n i) (physicalQuantile N (V n) y)) atTop (𝓝 y))
    (hMax : ∀ y>0, ∃ ε : ℕ→ℝ,Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,0≤ε n ∧ ∀ i∈B n,blockCutProb μ (m n i) (physicalQuantile N (V n) y)≤ε n)
    (centre : ℕ→ι→Fin d→ℝ) (hMesh : PhysicalFaceCalibration μ B m centre N V)
    (ν : ℕ→Measure (RDLocation d)) (hν : ∀ n, IsFiniteMeasure (ν n))
    (u : ℕ→Ω→ℕ→RDLocation d→ℝ) (xmax : ℕ→Ω→ℕ→RDLocation d)
    (block : ℕ→ι→Set (RDLocation d)) (L width : ℕ→ℝ) (hL : ∀ n,0<L n)
    (hMode : ∀ᶠ n in atTop,∀ ω∈G n,∀ j,shifted n ω j≤F₁ n→
      Nonempty (RDModeInputs (shifted n ω) (E n ω) j (ν n) (u n ω j) (xmax n ω j)
        (block n (src n ω j)) (centre n (src n ω j)) (L n) (width n)
        ((2*((B n).card:ℝ)+1)*η n/σ n) (δ n)))
    (hmBar : ∀ n j,Measurable (fun ω=>actualRDBarycentres ν u L n ω j))
    (hmXmax : ∀ n j,Measurable (fun ω=>actualRDMaxima xmax L n ω j))
    (J : Finset κ) (a b : κ→ℝ) (lo hi : κ→Fin d→ℝ) (t : κ→ℝ)
    (ha : ∀ j∈J,0<a j) (hab : ∀ j∈J,a j≤b j) (ht : ∀ j∈J,0≤t j)
    (hd : J.toSet.PairwiseDisjoint (fun j=>(Ioc (a j) (b j)) ×ˢ spatialBox (lo j) (hi j)))
    (hBox : ∀ j∈J,∀ i,0≤lo j i ∧ lo j i≤hi j i ∧ hi j i≤1)
    (hInt : ∀ j∈J,∀ y>0,Tendsto
      (fun n=>∑ i∈spatialFilter (B n) (centre n) (lo j) (hi j),
        blockCutProb μ (m n i) (physicalQuantile N (V n) y)) atTop
        (𝓝 (y*((volume : Measure (Fin d→ℝ)).real (spatialBox (lo j) (hi j)))))) :
    let limit := Real.exp (-(∑ j∈J,(1-Real.exp (-t j))*((b j-a j)*(∏ i : Fin d,(hi j i-lo j i)))))
    Tendsto (fun n=>∫ ω,Real.exp (-(∑' j,
      markedTest J a b lo hi t (unfolded N (V n) (E n ω j)) (actualRDBarycentres ν u L n ω j))) ∂μ)
      atTop (𝓝 limit) ∧
    Tendsto (fun n=>∫ ω,Real.exp (-(∑' j,
      markedTest J a b lo hi t (unfolded N (V n) (E n ω j)) (actualRDMaxima xmax L n ω j))) ∂μ)
      atTop (𝓝 limit) := by
  let Bar := actualRDBarycentres ν u L
  let Max := actualRDMaxima xmax L
  have hMark : ∀ᶠ n in atTop,∀ ω∈G n,∀ j,shifted n ω j≤F₁ n→
    (∀ i, |Bar n ω j i-centre n (src n ω j) i|≤δ n) ∧
    (∀ i, |Max n ω j i-centre n (src n ω j) i|≤δ n) := by
    filter_upwards [hMode] with n hn
    intro ω hω j hj
    have H := hGood n ω hω
    have hCard := ordered_low_index_bound H hj
    have hNum : (j:ℝ)≤(B n).card := by exact_mod_cast hCard.le
    have hη := H.shift_small.1
    have hσ := hη.trans_lt H.shift_small.2
    have hR : (((j:ℝ)+1)+j)*η n/σ n≤(2*((B n).card:ℝ)+1)*η n/σ n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hη) hσ.le
    letI := hν n
    obtain ⟨C⟩ := hn ω hω j hj
    obtain ⟨hBar,hMax⟩ := true_state_barycentre_and_maximum H hj C.weight_nonneg C.row_budget C.bessel
      C.spectral_form_cut C.ims_form (ν n) C.measurable_block C.square_integrable C.τ_square_integrable
      C.localized_square_integrable C.χ_contracts C.χ_supported C.u_normalized C.τ_normalized C.diagonal_overlap
      (hL n) C.centre_in_cube C.width_nonneg C.coordinate_domain C.block_coordinate hR C.local_constant_nonnegative C.local_small
    exact ⟨fun i=>(hBar i).trans C.budget_barycentre,
      fun i=>(hMax _ C.max_is_global C.elliptic_ball i).trans C.budget_maximum⟩
  let v := fun j=>(volume : Measure (Fin d→ℝ)).real (spatialBox (lo j) (hi j))
  let limit := Real.exp (-(∑ j∈J,(1-Real.exp (-t j))*((b j-a j)*v j)))
  let blk := fun n=>∫ ω,Real.exp (-(∑ i∈B n,
       markedTest J a b lo hi t (unfolded N (V n) (m n i ω)) (centre n i))) ∂μ
  have hblk : Tendsto blk atTop (𝓝 limit) :=
    actual_spatial_block_laplace μ B m centre hm hIndep N hN V hV hQ hMax
      J a b lo hi t ha hab ht hd v (fun _ _=>measureReal_nonneg) hInt
  have hI (y : ℝ) (hy : 0<y) : Tendsto
      (fun n=>∑ i∈B n,blockUnfoldProb μ N (V n) y (m n i)) atTop (𝓝 y) := by
    simpa using physical_block_intensity μ B m N hN V hV 1 zero_le_one hQ (fun _ hy=>by simpa using hB _ hy) hy
  have hT (Z : ℕ→Ω→ℕ→Fin d→ℝ) (hmZ : ∀ n j,Measurable (fun ω=>Z n ω j))
      (hMark : ∀ᶠ n in atTop,∀ ω∈G n,∀ j,shifted n ω j≤F₁ n→∀ i,|Z n ω j i-centre n (src n ω j) i|≤δ n) :
      Tendsto (fun n=>∫ ω,Real.exp (-(∑' j,
        markedTest J a b lo hi t (unfolded N (V n) (E n ω j)) (Z n ω j))) ∂μ) atTop (𝓝 limit) := by
    have hD := original_spatial_laplace_transfer μ B m shifted E src G hG hGprob F₁ F₂ η σ δ
      hGood N V hN hV hC hδ hMod hm hE hLocal hI hQ centre Z hmZ hMark hMesh J a b lo hi t ha hab ht
    have hZero : Tendsto (fun n=>(∫ ω,Real.exp (-(∑' j,
        markedTest J a b lo hi t (unfolded N (V n) (E n ω j)) (Z n ω j))) ∂μ)-blk n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hD)
    simpa only [zero_add,sub_add_cancel] using hZero.add hblk
  have hEq : limit=Real.exp (-(∑ j∈J,(1-Real.exp (-t j))*((b j-a j)*(∏ i : Fin d,(hi j i-lo j i))))) := by
    dsimp [limit]
    congr 2
    refine Finset.sum_congr rfl fun j hj=>?_ 
    rw [show v j=∏ i : Fin d,(hi j i-lo j i) from spatial_box_real_volume (fun i=>(hBox j hj i).2.1)]
  rw [←hEq]
  exact ⟨hT Bar hmBar (hMark.mono (fun _ h ω hω j hj=>(h ω hω j hj).1)),
    hT Max hmXmax (hMark.mono (fun _ h ω hω j hj=>(h ω hω j hj).2))⟩

end LifshitzEnergy
