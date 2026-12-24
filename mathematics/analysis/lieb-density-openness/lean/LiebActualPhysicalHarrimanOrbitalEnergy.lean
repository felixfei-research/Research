import LiebActualPhysicalColumnEnergy

/-! Actual physical Harriman orbitals are orthonormal under full
Cartesian Lebesgue measure, and every literal differentiated
orbital has a positive-mass energy bound under the genuine AC
marginal. The conservative AC rate constant 16 is sufficient for
the original dimension-dependent kinetic inequality. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal BigOperators ComplexConjugate
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "Z" => (Fin d→ℝ)

theorem actual_physical_harriman_orthonormality (H : ActualHarrimanPhysicalInput d)
    (hMarg : ∀ᵐ t ∂volume,(∫ y : Z,(H.f ((0:Fin (d+1)).insertNth t y))^2)=(H.a t)^2)
    (k l : Fin (N+1)) :
    let u := actualCartesianHarrimanOrbital H.a H.m (N+1) H.f
    Integrable (fun x=>conj (u k x)*u l x) ∧
      (∫ x,conj (u k x)*u l x)=(if k=l then 1 else 0) := by
  let e := actualCartesianHeadTail d
  let f' (p : ℝ×Z) := H.f ((0:Fin (d+1)).insertNth p.1 p.2)
  have he (p : ℝ×Z) : e.symm p=(0:Fin (d+1)).insertNth p.1 p.2 := by
    unfold e actualCartesianHeadTail
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  have hfe : f'=H.f ∘ e.symm := by funext p; rw [Function.comp_apply,he]
  have hfM' : Measurable f' := hfe ▸ H.fMeasure.comp e.symm.measurable
  have hp := (actual_cartesian_head_tail_measure d).symm e
  have hF' : Integrable (fun p=>(f' p)^2) ((volume : Measure ℝ).prod (volume : Measure Z)) := by
    simp_rw [hfe,Function.comp_apply]
    exact (hp.integrable_comp_emb e.symm.measurableEmbedding).mpr
      ((memLp_two_iff_integrable_sq H.fMem.aestronglyMeasurable).mp H.fMem)
  have hC := actual_AC_interval_representation_continuous H.a H.da H.daMem H.aAC
  have hAI := (memLp_two_iff_integrable_sq H.aMem.aestronglyMeasurable).mp H.aMem
  have h := actual_harriman_orthonormality volume H.a H.m H.posMass hC hAI H.aMass (N+1) f' hfM' hF' hMarg k l
  let G (p : ℝ×Z) := conj (harrimanOrbital H.a H.m (N+1) f' k p)*harrimanOrbital H.a H.m (N+1) f' l p
  have hEq (x : E) : conj (actualCartesianHarrimanOrbital H.a H.m (N+1) H.f k x)*
      actualCartesianHarrimanOrbital H.a H.m (N+1) H.f l x=G (e x) := by
    rw [actual_cartesian_head_tail_apply]
    rfl
  dsimp only
  simp_rw [hEq]
  have hmp := actual_cartesian_head_tail_measure d
  exact ⟨(hmp.integrable_comp_emb e.measurableEmbedding).mpr h.1,(hmp.integral_comp e.measurableEmbedding G).trans h.2⟩

theorem actual_physical_harriman_orbital_measurable_memLp (H : ActualHarrimanPhysicalInput d)
    (k : Fin (N+1)) :
    let u := actualCartesianHarrimanOrbital H.a H.m (N+1) H.f k
    let du := actualCartesianHarrimanOrbitalJet H.a H.m (N+1) H.f H.df k
    Measurable u ∧ MemLp u 2 ∧ ∀ j,Measurable (du j) ∧ MemLp (du j) 2 := by
  let u := actualCartesianHarrimanOrbital H.a H.m (N+1) H.f k
  let du := actualCartesianHarrimanOrbitalJet H.a H.m (N+1) H.f H.df k
  let b : ℝ := (k:ℕ)-(((N+1:ℕ):ℝ)-1)/2
  let P := actualHarrimanPhaseMultiplier (n:=d) H.a H.m b
  let DP := actualHarrimanPhaseMultiplierJet (n:=d) H.a H.m b
  have hAc := actual_AC_interval_representation_continuous H.a H.da H.daMem H.aAC
  have hAI := (memLp_two_iff_integrable_sq H.aMem.aestronglyMeasurable).mp H.aMem
  obtain ⟨hP,hDP⟩ := actual_Harriman_phase_cartesian_continuity (n:=d) H.a H.m b hAc hAI
  have he : u=(fun x=>P x*(H.f x:ℂ)) := by
    funext x; exact actual_Cartesian_Harriman_orbital_product H.a H.m (N+1) H.f k x
  have hde (j) : du j=(fun x=>P x*(H.df j x:ℂ)+DP j x*(H.f x:ℂ)) := by
    funext x; exact actual_Cartesian_Harriman_orbital_jet_product H.a H.m (N+1) H.f H.df k j x
  have hOrb := actual_Cartesian_Harriman_orbital_weak_graph H.a H.da H.m H.posMass H.aMem H.daMem H.aAC
    (N+1) k H.approx H.approxJet H.f H.df H.approxContinuous H.approxJetContinuous H.approxCompact H.approxJetCompact
    H.approxDerivative H.fMem H.dfMem H.approxStrong H.approxJetStrong
  refine ⟨?_,hOrb.1,fun j=>⟨?_,hOrb.2.1 j⟩⟩
  · change Measurable u
    rw [he]
    exact hP.measurable.mul (Complex.continuous_ofReal.measurable.comp H.fMeasure)
  · change Measurable (du j)
    rw [hde]
    exact (hP.measurable.mul (Complex.continuous_ofReal.measurable.comp (H.dfMeasure j))).add
      ((hDP j).measurable.mul (Complex.continuous_ofReal.measurable.comp H.fMeasure))

theorem actual_physical_harriman_orbital_direction_energy (H : ActualHarrimanPhysicalInput d)
    (k : Fin (N+1)) (j : Fin (d+1)) :
    H.m*(∫ x,‖actualCartesianHarrimanOrbitalJet H.a H.m (N+1) H.f H.df k j x‖^2)≤
      (∫ x,(H.df j x)^2)+16*(2*Real.pi*((k:ℕ)-(((N+1:ℕ):ℝ)-1)/2))^2*
        (if j=0 then 1 else 0:ℝ)^2*(∫ t,(H.da t)^2) := by
  obtain ⟨K,hK,hRate,hE⟩ := actual_Harriman_AC_phase_rate_energy H.a H.da H.m H.posMass H.aMass H.aMem H.daMem H.aAC
  let c : ℝ := 2*Real.pi*((k:ℕ)-(((N+1:ℕ):ℝ)-1)/2)
  let v : ℝ := if j=0 then 1 else 0
  let L : ℝ := c^2*K^2*v^2
  let du := actualCartesianHarrimanOrbitalJet H.a H.m (N+1) H.f H.df k j
  have hDI := (memLp_two_iff_integrable_sq (H.dfMem j).aestronglyMeasurable).mp (H.dfMem j)
  have hFI := (memLp_two_iff_integrable_sq H.fMem.aestronglyMeasurable).mp H.fMem
  have hD := (actual_physical_harriman_orbital_measurable_memLp (N:=N) H k).2.2 j
  have hUI := (memLp_two_iff_integrable_sq_norm hD.2.aestronglyMeasurable).mp hD.2
  have hDom : Integrable (fun x=>((H.df j x)^2+L*(H.f x)^2)/H.m) := (hDI.add (hFI.const_mul L)).div_const _
  have hB (x : E) : ‖du x‖^2≤((H.df j x)^2+L*(H.f x)^2)/H.m := by
    unfold du actualCartesianHarrimanOrbitalJet
    rw [actual_harriman_orbital_gradient_square H.a H.m H.posMass]
    rw [Fin.insertNth_removeNth,Function.update_eq_self]
    apply div_le_div_of_nonneg_right _ H.posMass.le
    have hR : ((H.a (x 0))^2/H.m)^2≤K^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hK).mpr (hRate (x 0))
    have hL := mul_le_mul_of_nonneg_left hR (show 0≤(H.f x)^2*c^2*v^2 by positivity)
    change _≤(H.df j x)^2+L*(H.f x)^2
    dsimp [L,c,v] at hL ⊢
    push_cast at hL ⊢
    nlinarith only [hL]
  have hLe := integral_mono hUI hDom hB
  rw [integral_div,integral_add hDI (hFI.const_mul L),integral_const_mul,H.fMass] at hLe
  have hMul := mul_le_mul_of_nonneg_left hLe H.posMass.le
  have hc : H.m*((∫ x,(H.df j x)^2)+L*H.m)/H.m=(∫ x,(H.df j x)^2)+L*H.m := by
    field_simp [H.posMass.ne']
  rw [←mul_div_assoc,hc] at hMul
  change H.m*(∫ x,‖du x‖^2)≤(∫ x,(H.df j x)^2)+16*c^2*v^2*(∫ t,(H.da t)^2)
  have hLE : L*H.m=16*c^2*v^2*(∫ t,(H.da t)^2) := by
    unfold L
    calc
      _ = c^2*v^2*(H.m*K^2) := by ring
      _ = _ := by rw [hE]; ring
  rw [hLE] at hMul
  exact hMul

#print axioms actual_physical_harriman_orthonormality
#print axioms actual_physical_harriman_orbital_measurable_memLp
#print axioms actual_physical_harriman_orbital_direction_energy
end LiebFiniteSpinSewing
