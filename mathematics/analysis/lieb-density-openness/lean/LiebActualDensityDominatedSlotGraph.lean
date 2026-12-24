import LiebActualSmoothPairScalarApprox

/-! Actual density-weighted integrability supplies the physical
weak-slot graph theorem even for a currently multiplied field:
its norm need only be dominated by the original wavefunction.
The original density and exchange law, not those of the new field,
supply the bound. -/
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

theorem actual_density_dominated_multiplier_L2 (r : E→ℝ) (F G : ActualPhysicalConfigApprox N d V)
    (hr : Measurable r) (hR : ∀ᵐ x ∂volume,(r x)^2=actualSpinPhysicalDensity F.value x)
    (hSym : ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,‖F.value (actualPhysicalPermute σ x)‖=‖F.value x‖)
    (hDom : ∀ᵐ x ∂volume,‖G.value x‖≤‖F.value x‖)
    (a : E→ℝ) (ha : Measurable a) (hA : MemLp (fun x=>r x*a x) 2) (j:J) :
    MemLp (fun x=>a (x j) • G.value x) 2 := by
  let D x := r x*a x
  have hDm : Measurable D := hr.mul ha
  have hD0 : ∀ᵐ x ∂volume,r x=0→D x=0 := Eventually.of_forall fun x hx=>by simp [D,hx]
  have hL := (actual_density_weighted_slot_L2 r D F.value hr hDm hA F.valueMem hR hD0 hSym j).1
  have hzero := actual_density_slot_node_locality r F hr hR hSym j (0,0)
  have hEq : (fun x:X=>a (x j) • F.value x)=ᵐ[volume] actualDensityWeightedSlot r D F.value j := by
    filter_upwards [hzero] with x hx
    by_cases h : r (x j)=0
    · simp [actualDensityWeightedSlot,D,h,(hx h).1]
    · simp only [actualDensityWeightedSlot,D,mul_comm (r (x j)),mul_div_cancel_right₀ _ h]
  have hF := (memLp_congr_ae hEq).mpr hL
  apply hF.of_le_mul ((ha.comp (measurable_pi_apply j)).aestronglyMeasurable.smul G.valueMem.aestronglyMeasurable) (c:=1)
  filter_upwards [hDom] with x hx
  change ‖a (x j) • G.value x‖≤1*‖a (x j) • F.value x‖
  rw [norm_smul,norm_smul,one_mul]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

theorem actual_smooth_pair_density_dominated_slot_graph (Ω : Set X)
    (F G : ActualPhysicalConfigApprox N d V) (hG : ActualConfigDirichletSupported Ω G)
    (r s : ActualPhysicalRootApprox d)
    (hRn : ∀ x,0≤r.f x) (hR : ∀ᵐ x ∂volume,(r.f x)^2=actualSpinPhysicalDensity F.value x)
    (hSym : ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,‖F.value (actualPhysicalPermute σ x)‖=‖F.value x‖)
    (hDom : ∀ᵐ x ∂volume,‖G.value x‖≤‖F.value x‖)
    (A AR AS : ℝ→ℝ→ℝ) (C W : ℝ) (hC : 0≤C) (hW : 0≤W)
    (hA : ∀ u v,0≤A u v ∧ A u v≤1)
    (hAC : Continuous (fun p:ℝ×ℝ=>A p.1 p.2))
    (hRC : Continuous (fun p:ℝ×ℝ=>AR p.1 p.2))
    (hSC : Continuous (fun p:ℝ×ℝ=>AS p.1 p.2))
    (hB : ∀ u v,|AR u v|≤C ∧ |AS u v|≤C)
    (hWB : ∀ u v,0≤u→|u*AR u v|≤W ∧ |u*AS u v|≤W)
    (hDer : ∀ (u v : ℝ→ℝ) (t du dv:ℝ),HasDerivAt u du t→HasDerivAt v dv t→
      HasDerivAt (fun x=>A (u x) (v x)) (AR (u t) (v t)*du+AS (u t) (v t)*dv) t) (j:J) :
    let q (x:E) := A (r.f x) (s.f x)
    let dq (l:Fin (d+1)) x := AR (r.f x) (s.f x)*r.df l x+AS (r.f x) (s.f x)*s.df l x
    ActualConfigDirichletGraph Ω (fun x=>q (x j) • G.value x)
      (fun i x=>q (x j) • G.jet i x+actualSlotMultiplierJet dq j i x • G.value x) := by
  let q x := A (r.f x) (s.f x)
  let dq l x := AR (r.f x) (s.f x)*r.df l x+AS (r.f x) (s.f x)*s.df l x
  obtain ⟨hq,hQ,hD,qN,dqN,L,hqN,hBN,hdqN,hDerv,hL,hBL,hDN,hP,hDS⟩ :=
    actual_smooth_pair_scalar_approx r s A AR AS C hC hA hAC hRC hSC hB hDer
  have hRM : Measurable (fun x:E=>r.f x*AR (r.f x) (s.f x)) :=
    r.fMeasure.mul (hRC.measurable.comp (r.fMeasure.prodMk s.fMeasure))
  have hSM : Measurable (fun x:E=>r.f x*AS (r.f x) (s.f x)) :=
    r.fMeasure.mul (hSC.measurable.comp (r.fMeasure.prodMk s.fMeasure))
  have hWeighted (l:Fin (d+1)) : MemLp (fun x=>r.f x*dq l x) 2 := by
    have hP := actual_fixed_real_multiplier_memLp volume (fun x=>r.f x*AR (r.f x) (s.f x)) (r.df l) hRM.aestronglyMeasurable
      (r.dfMem l) W (fun x=>by simpa only [Real.norm_eq_abs] using (hWB (r.f x) (s.f x) (hRn x)).1)
    have hQ := actual_fixed_real_multiplier_memLp volume (fun x=>r.f x*AS (r.f x) (s.f x)) (s.df l) hSM.aestronglyMeasurable
      (s.dfMem l) W (fun x=>by simpa only [Real.norm_eq_abs] using (hWB (r.f x) (s.f x) (hRn x)).2)
    have h := hP.add hQ
    apply (memLp_congr_ae ?_).mp h
    filter_upwards [] with x
    simp only [Pi.add_apply,dq]
    ring
  have hdm l : Measurable (dq l) := ((hRC.measurable.comp (r.fMeasure.prodMk s.fMeasure)).mul (r.dfMeasure l)).add
    ((hSC.measurable.comp (r.fMeasure.prodMk s.fMeasure)).mul (s.dfMeasure l))
  have hWphys (i:I) : MemLp (fun x=>actualSlotMultiplierJet dq j i x • G.value x) 2 := by
    by_cases he : i.1=j
    · simpa only [actualSlotMultiplierJet,if_pos he] using actual_density_dominated_multiplier_L2 r.f F G r.fMeasure hR hSym hDom
        (dq i.2) (hdm i.2) (hWeighted i.2) j
    · simp [actualSlotMultiplierJet,he]
  exact actual_weak_slot_multiplier_graph Ω G hG j q dq qN dqN hq hQ hqN hBN hdqN hDerv L hL hBL hD hDN hP hDS hWphys

#print axioms actual_density_dominated_multiplier_L2
#print axioms actual_smooth_pair_density_dominated_slot_graph
end LiebFiniteSpinSewing
