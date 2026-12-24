import LiebActualRootEqualityLocality

/-! Strong continuity of the literal derivative of min(r,s) in the
actual scalar root graphs. The switching boundary is harmless because
the genuine weak jets coincide on the equality set. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

def actualPhysicalMinJet (r s : ActualPhysicalRootApprox d) (j : J) (x : E) :=
  if s.f x<r.f x then s.df j x else r.df j x

theorem actual_physical_min_jet_mem (r s : ActualPhysicalRootApprox d) (j : J) :
    MemLp (actualPhysicalMinJet r s j) 2 := by
  let A : Set E := {x | s.f x<r.f x}
  have hA : MeasurableSet A := measurableSet_lt s.fMeasure r.fMeasure
  have hL := ((s.dfMem j).indicator hA).add ((r.dfMem j).indicator hA.compl)
  apply (memLp_congr_ae ?_).mp hL
  filter_upwards [] with x
  by_cases hx : x∈A
  · have h : s.f x<r.f x := hx
    have hh : x∉Aᶜ := by simpa using hx
    simp [actualPhysicalMinJet,h,Set.indicator_of_mem hx,Set.indicator_of_notMem hh]
  · have hxc : x∈Aᶜ := hx
    have h : ¬s.f x<r.f x := hx
    simp [actualPhysicalMinJet,h,Set.indicator_of_mem hxc,Set.indicator_of_notMem hx]

theorem actual_physical_min_jet_nodes (r s : ActualPhysicalRootApprox d)
    (hr : ∀ x,0≤r.f x) (hs : ∀ x,0≤s.f x) (j : J) :
    ∀ᵐ x ∂volume,(min (r.f x) (s.f x)=0)→actualPhysicalMinJet r s j x=0 := by
  filter_upwards [actual_physical_root_jet_locality r j,actual_physical_root_jet_locality s j] with x hx hy hz
  by_cases h : s.f x<r.f x
  · rw [min_eq_right h.le] at hz
    simp [actualPhysicalMinJet,h,hy hz]
  · rw [min_eq_left (le_of_not_gt h)] at hz
    simp [actualPhysicalMinJet,h,hx hz]

theorem actual_physical_min_jet_strong_ae (r s : ℕ→ActualPhysicalRootApprox d)
    (r0 s0 : ActualPhysicalRootApprox d) (j : J)
    (hPoint : ∀ᵐ x ∂volume,Tendsto (fun n=>(r n).f x) atTop (𝓝 (r0.f x)) ∧
      Tendsto (fun n=>(s n).f x) atTop (𝓝 (s0.f x)))
    (hr : Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hs : Tendsto (fun n=>∫ x,((s n).df j x-s0.df j x)^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(actualPhysicalMinJet (r n) (s n) j x-actualPhysicalMinJet r0 s0 j x)^2) atTop (𝓝 0) := by
  let B n (x:E) : ℝ := if (s n).f x<(r n).f x then 1 else 0
  let B0 (x:E) : ℝ := if s0.f x<r0.f x then 1 else 0
  let D n x := (s n).df j x-(r n).df j x
  let D0 x := s0.df j x-r0.df j x
  have hb n x : ‖B n x‖≤1 := by unfold B; split <;> simp
  have hb0 x : ‖B0 x‖≤1 := by unfold B0; split <;> simp
  have hbm n : Measurable (B n) := measurable_const.ite (measurableSet_lt (s n).fMeasure (r n).fMeasure) measurable_const
  have hb0m : Measurable B0 := measurable_const.ite (measurableSet_lt s0.fMeasure r0.fMeasure) measurable_const
  have hd n : MemLp (D n) 2 := ((s n).dfMem j).sub ((r n).dfMem j)
  have hd0 : MemLp D0 2 := (s0.dfMem j).sub (r0.dfMem j)
  have hDiff : Tendsto (fun n=>∫ x,(D n x-D0 x)^2) atTop (𝓝 0) := by
    have h := actual_L2_subtract_limits volume (fun n=>(s n).df j) (fun n=>(r n).df j) (s0.df j) (r0.df j)
      (fun n=>(memLp_two_iff_integrable_sq_norm (((s n).dfMem j).sub (s0.dfMem j)).aestronglyMeasurable).mp (((s n).dfMem j).sub (s0.dfMem j)))
      (fun n=>(memLp_two_iff_integrable_sq_norm (((r n).dfMem j).sub (r0.dfMem j)).aestronglyMeasurable).mp (((r n).dfMem j).sub (r0.dfMem j)))
      (fun n=>(memLp_two_iff_integrable_sq_norm ((hd n).sub hd0).aestronglyMeasurable).mp ((hd n).sub hd0))
      (by simpa only [Real.norm_eq_abs,sq_abs] using hs) (by simpa only [Real.norm_eq_abs,sq_abs] using hr)
    simpa only [Real.norm_eq_abs,sq_abs,D,D0] using h
  have hP : ∀ᵐ x ∂volume,D0 x=0 ∨ Tendsto (fun n=>B n x) atTop (𝓝 (B0 x)) := by
    filter_upwards [hPoint,actual_root_equality_jet_locality r0 s0 j] with x hx he
    rcases lt_trichotomy (s0.f x) (r0.f x) with h|h|h
    · right
      rw [show B0 x=1 by simp [B0,h]]
      apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
      filter_upwards [hx.2.eventually_lt hx.1 h] with n hn
      simp [B,B0,hn,h]
    · left
      simp [D0,he h.symm]
    · right
      rw [show B0 x=0 by simp [B0,not_lt.mpr h.le]]
      apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
      filter_upwards [hx.1.eventually_lt hx.2 h] with n hn
      simp [B,not_lt.mpr hn.le]
  have hT := actual_weighted_slice_strong_multiplication volume D0 D B0 B 1 (by norm_num) hb0 hb
    hd0.aestronglyMeasurable (fun n=>(hd n).aestronglyMeasurable) hb0m.aestronglyMeasurable
    (fun n=>(hbm n).aestronglyMeasurable)
    ((memLp_two_iff_integrable_sq hd0.aestronglyMeasurable).mp hd0)
    (fun n=>(memLp_two_iff_integrable_sq (hd n).aestronglyMeasurable).mp (hd n))
    (fun n=>(memLp_two_iff_integrable_sq ((hd n).sub hd0).aestronglyMeasurable).mp ((hd n).sub hd0))
    hDiff hP
  let V n x := D n x • B n x
  let V0 x := D0 x • B0 x
  have hProd {D B : E→ℝ} (hD : MemLp D 2) (hB : Measurable B) (hbr : ∀ x,‖B x‖≤1) :
      MemLp (fun x=>D x • B x) 2 := by
    apply hD.of_le_mul (hD.aestronglyMeasurable.smul hB.aestronglyMeasurable) (c:=1)
    filter_upwards [] with x
    rw [norm_smul,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hbr x)
  have hMem n : MemLp (V n) 2 := hProd (hd n) (hbm n) (hb n)
  have hMem0 : MemLp V0 2 := hProd hd0 hb0m hb0
  have hSum := actual_L2_addition_from_strong volume (fun n=>(r n).df j) V (r0.df j) V0
    (fun n=>((r n).dfMem j).aestronglyMeasurable) (fun n=>(hMem n).aestronglyMeasurable)
    (r0.dfMem j).aestronglyMeasurable hMem0.aestronglyMeasurable
    (fun n=>(memLp_two_iff_integrable_sq_norm ((r n).dfMem j).aestronglyMeasurable).mp ((r n).dfMem j))
    (fun n=>(memLp_two_iff_integrable_sq_norm (hMem n).aestronglyMeasurable).mp (hMem n))
    ((memLp_two_iff_integrable_sq_norm (r0.dfMem j).aestronglyMeasurable).mp (r0.dfMem j))
    ((memLp_two_iff_integrable_sq_norm hMem0.aestronglyMeasurable).mp hMem0)
    (by simpa only [Real.norm_eq_abs,sq_abs] using hr) hT
  apply hSum.congr'
  filter_upwards [] with n
  apply integral_congr_ae
  filter_upwards [] with x
  have he (R S : ActualPhysicalRootApprox d) :
      R.df j x+(S.df j x-R.df j x)*(if S.f x<R.f x then (1:ℝ) else 0)=actualPhysicalMinJet R S j x := by
    unfold actualPhysicalMinJet
    split <;> ring
  simp only [V,V0,D,D0,B,B0,smul_eq_mul,Real.norm_eq_abs,sq_abs,actualPhysicalMinJet]
  split <;> split <;> ring
#print axioms actual_physical_min_jet_mem
#print axioms actual_physical_min_jet_nodes
#print axioms actual_physical_min_jet_strong_ae
end LiebFiniteSpinSewing
