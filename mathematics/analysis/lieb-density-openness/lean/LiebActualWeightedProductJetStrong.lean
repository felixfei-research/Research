import LiebActualPhysicalMultiplierStrong

/-! Actual physical U-type products and their two literal derivative
terms have strong whole-configuration limits, given the actual scalar
factor limits and density-weighted Cartesian derivative numerators.
No graph realization of these product jets is claimed here. -/
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "V" => ActualSpinFibre N s K
local notation "A" => ActualSpinString N s
local notation "I" => (J×Fin (d+1))

def actualPhysicalWeightedProduct (a : J→E→ℝ) (F : ActualPhysicalConfigApprox N d V) (x : X) :=
  actualPhysicalFiniteFactor Finset.univ a x • F.value x

def actualPhysicalWeightedProductJet (r : E→ℝ) (a : J→E→ℝ) (D : I→E→ℝ)
    (F : ActualPhysicalConfigApprox N d V) (i : I) (x : X) :=
  actualPhysicalFiniteFactor Finset.univ a x • F.jet i x+
    actualPhysicalFiniteFactor (Finset.univ.erase i.1) a x • actualDensityWeightedSlot r (D i) F.value i.1 x

theorem actual_weighted_product_value_jet_strong
    (F : ℕ→ActualPhysicalConfigApprox N d V) (F0 : ActualPhysicalConfigApprox N d V)
    (r : ℕ→E→ℝ) (r0 : E→ℝ) (a : ℕ→J→E→ℝ) (a0 : J→E→ℝ)
    (D : ℕ→I→E→ℝ) (D0 : I→E→ℝ)
    (hr : ∀ n,Measurable (r n)) (hr0 : Measurable r0)
    (hAM : ∀ n j,Measurable (a n j)) (hA0M : ∀ j,Measurable (a0 j))
    (hA : ∀ n j x,0≤a n j x ∧ a n j x≤1) (hA0 : ∀ j x,0≤a0 j x ∧ a0 j x≤1)
    (hPt : ∀ j,∀ᵐ x ∂volume,r0 x≠0→Tendsto (fun n=>a n j x) atTop (𝓝 (a0 j x)))
    (hD : ∀ n i,Measurable (D n i)) (hD0 : ∀ i,Measurable (D0 i))
    (hDM : ∀ n i,MemLp (D n i) 2) (hDM0 : ∀ i,MemLp (D0 i) 2)
    (hrn : ∀ n x,0≤r n x) (hrn0 : ∀ x,0≤r0 x)
    (hR : ∀ n,∀ᵐ x ∂volume,(r n x)^2=actualSpinPhysicalDensity (F n).value x)
    (hR0 : ∀ᵐ x ∂volume,(r0 x)^2=actualSpinPhysicalDensity F0.value x)
    (hz : ∀ n i,∀ᵐ x ∂volume,r n x=0→D n i x=0)
    (hz0 : ∀ i,∀ᵐ x ∂volume,r0 x=0→D0 i x=0)
    (hF : Tendsto (fun n=>∫ x,‖(F n).value x-F0.value x‖^2) atTop (𝓝 0))
    (hFj : ∀ i,Tendsto (fun n=>∫ x,‖(F n).jet i x-F0.jet i x‖^2) atTop (𝓝 0))
    (hDs : ∀ i,Tendsto (fun n=>∫ x,(D n i x-D0 i x)^2) atTop (𝓝 0))
    (sgn : Equiv.Perm J→ℝ) (hs : ∀ σ,|sgn σ|=1)
    (hLaw : ∀ n σ,∀ᵐ x ∂volume,∀ b : A,(F n).value (actualPhysicalPermute σ x) (fun j=>b (σ j))=sgn σ • (F n).value x b)
    (hLaw0 : ∀ σ,∀ᵐ x ∂volume,∀ b : A,F0.value (actualPhysicalPermute σ x) (fun j=>b (σ j))=sgn σ • F0.value x b) :
    Tendsto (fun n=>∫ x,‖actualPhysicalWeightedProduct (a n) (F n) x-
      actualPhysicalWeightedProduct a0 F0 x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖actualPhysicalWeightedProductJet (r n) (a n) (D n) (F n) i x-
      actualPhysicalWeightedProductJet r0 a0 D0 F0 i x‖^2) atTop (𝓝 0) := by
  have hSym n (σ : Equiv.Perm J) : ∀ᵐ x ∂volume,‖(F n).value (actualPhysicalPermute σ x)‖=‖(F n).value x‖ := by
    filter_upwards [hLaw n σ] with x hx
    exact actual_spin_norm_unit_relabel σ ((F n).value x) ((F n).value (actualPhysicalPermute σ x)) (sgn σ) (hs σ) hx
  have hSym0 (σ : Equiv.Perm J) : ∀ᵐ x ∂volume,‖F0.value (actualPhysicalPermute σ x)‖=‖F0.value x‖ := by
    filter_upwards [hLaw0 σ] with x hx
    exact actual_spin_norm_unit_relabel σ (F0.value x) (F0.value (actualPhysicalPermute σ x)) (sgn σ) (hs σ) hx
  have hZ j i := actual_density_slot_node_locality r0 F0 hr0 hR0 hSym0 j i
  have hVZ (j : J) : ∀ᵐ x ∂volume,r0 (x j)=0→F0.value x=0 :=
    (hZ j (0,0)).mono fun _ hx h=> (hx h).1
  refine ⟨actual_finite_physical_product_strong Finset.univ a a0 r0 (fun n=>(F n).value) F0.value
    hAM hA0M hA hA0 (fun n=>(F n).valueMem) F0.valueMem hF hPt hVZ,?_⟩
  intro i
  let T n := actualDensityWeightedSlot (r n) (D n i) (F n).value i.1
  let T0 := actualDensityWeightedSlot r0 (D0 i) F0.value i.1
  have hTJ n : MemLp (T n) 2 := (actual_density_weighted_slot_L2 (r n) (D n i) (F n).value
    (hr n) (hD n i) (hDM n i) (F n).valueMem (hR n) (hz n i) (hSym n) i.1).1
  have hT0J : MemLp T0 2 := (actual_density_weighted_slot_L2 r0 (D0 i) F0.value
    hr0 (hD0 i) (hDM0 i) F0.valueMem hR0 (hz0 i) hSym0 i.1).1
  have hTS := actual_weighted_physical_slot_strong F F0 r (fun n=>D n i) r0 (D0 i) hr
    (fun n=>hD n i) hr0 (hD0 i) (fun n=>hDM n i) (hDM0 i) hrn hrn0 hR hR0
    (fun n=>hz n i) (hz0 i) hF (hDs i) sgn hs hLaw hLaw0 i.1
  have hJZ (j : J) : ∀ᵐ x ∂volume,r0 (x j)=0→F0.jet i x=0 :=
    (hZ j i).mono fun _ hx hz=> (hx hz).2
  have hTZ (j : J) : ∀ᵐ x ∂volume,r0 (x j)=0→T0 x=0 := by
    filter_upwards [hVZ j] with x hx hz
    simp [T0,actualDensityWeightedSlot,hx hz]
  let P n x := actualPhysicalFiniteFactor Finset.univ (a n) x • (F n).jet i x
  let P0 x := actualPhysicalFiniteFactor Finset.univ a0 x • F0.jet i x
  let Q n x := actualPhysicalFiniteFactor (Finset.univ.erase i.1) (a n) x • T n x
  let Q0 x := actualPhysicalFiniteFactor (Finset.univ.erase i.1) a0 x • T0 x
  have hp := actual_finite_physical_product_strong Finset.univ a a0 r0 (fun n=>(F n).jet i) (F0.jet i)
    hAM hA0M hA hA0 (fun n=>(F n).jetMem i) (F0.jetMem i) (hFj i) hPt hJZ
  have hq := actual_finite_physical_product_strong (Finset.univ.erase i.1) a a0 r0 T T0
    hAM hA0M hA hA0 hTJ hT0J hTS hPt hTZ
  have hm (S : Finset J) n := actual_physical_finite_factor_mem S (a n) (hAM n) (hA n)
  have hm0 (S : Finset J) := actual_physical_finite_factor_mem S a0 hA0M hA0
  have hPL n : MemLp (P n) 2 := actual_Hilbert_multiplier_memLp _ _ (hm _ n).1.aestronglyMeasurable ((F n).jetMem i) 1
    (fun x=>by rw [Real.norm_of_nonneg ((hm _ n).2 x).1]; exact ((hm _ n).2 x).2)
  have hP0L : MemLp P0 2 := actual_Hilbert_multiplier_memLp _ _ (hm0 _).1.aestronglyMeasurable (F0.jetMem i) 1
    (fun x=>by rw [Real.norm_of_nonneg ((hm0 _).2 x).1]; exact ((hm0 _).2 x).2)
  have hQL n : MemLp (Q n) 2 := actual_Hilbert_multiplier_memLp _ _ (hm _ n).1.aestronglyMeasurable (hTJ n) 1
    (fun x=>by rw [Real.norm_of_nonneg ((hm _ n).2 x).1]; exact ((hm _ n).2 x).2)
  have hQ0L : MemLp Q0 2 := actual_Hilbert_multiplier_memLp _ _ (hm0 _).1.aestronglyMeasurable hT0J 1
    (fun x=>by rw [Real.norm_of_nonneg ((hm0 _).2 x).1]; exact ((hm0 _).2 x).2)
  exact actual_memLp_add_strong _ _ _ _ hPL hQL hP0L hQ0L hp hq
#print axioms actual_weighted_product_value_jet_strong
end LiebFiniteSpinSewing
