import BaurDiskClosedLower
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace BaurAnnulus
set_option maxHeartbeats 1800000

abbrev BaurRestrictedL2 (s:Set ℂ) := Lp ℂ 2 ((volume:Measure ℂ).restrict s)

def baurRestrictLpLinear (s:Set ℂ):BaurPlaneL2→ₗ[ℂ] BaurRestrictedL2 s where
  toFun u := ((Lp.memLp u).restrict s).toLp u
  map_add' u v:=by
    apply Lp.ext
    filter_upwards [((Lp.memLp (u+v)).restrict s).coeFn_toLp,
      (((Lp.memLp u).restrict s).coeFn_toLp),
      (((Lp.memLp v).restrict s).coeFn_toLp),
      Lp.coeFn_add (((Lp.memLp u).restrict s).toLp u) (((Lp.memLp v).restrict s).toLp v),
      ae_restrict_of_ae (Lp.coeFn_add u v)] with z hz hu hv hadd hglobal
    simp only [Pi.add_apply] at *
    rw [hz,hglobal,hadd,hu,hv]
  map_smul' c u:=by
    apply Lp.ext
    filter_upwards [((Lp.memLp (c•u)).restrict s).coeFn_toLp,
      (((Lp.memLp u).restrict s).coeFn_toLp),
      Lp.coeFn_smul c (((Lp.memLp u).restrict s).toLp u),
      ae_restrict_of_ae (Lp.coeFn_smul c u)] with z hz hu hs hg
    simp only [Pi.smul_apply,RingHom.id_apply] at *
    rw [hz,hg,hs,hu]

theorem baur_restrict_norm_le (s:Set ℂ) (u:BaurPlaneL2):
    ‖baurRestrictLpLinear s u‖≤‖u‖ := by
  change ‖((Lp.memLp u).restrict s).toLp u‖≤‖u‖
  rw [Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

def baurRestrictLp (s:Set ℂ):BaurPlaneL2→L[ℂ] BaurRestrictedL2 s :=
  (baurRestrictLpLinear s).mkContinuous 1 (fun u=>by simpa using baur_restrict_norm_le s u)

def baurPhysicalState (Ω:Set ℂ) : Submodule ℂ BaurPlaneL2 := LinearMap.ker (baurRestrictLp Ωᶜ).toLinearMap

theorem baur_physical_state_closed (Ω:Set ℂ):IsClosed (baurPhysicalState Ω:Set BaurPlaneL2) :=
  isClosed_eq (baurRestrictLp Ωᶜ).continuous continuous_const

instance (Ω:Set ℂ):CompleteSpace (baurPhysicalState Ω) := (baur_physical_state_closed Ω).completeSpace_coe

theorem baur_state_iff_support (Ω:Set ℂ) (u:BaurPlaneL2):
    u∈baurPhysicalState Ω ↔ u=ᵐ[(volume:Measure ℂ).restrict Ωᶜ] 0 := by
  change ((Lp.memLp u).restrict Ωᶜ).toLp u=0 ↔ _
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have H:=((Lp.memLp u).restrict Ωᶜ).coeFn_toLp
  constructor
  · intro h;exact H.symm.trans h
  · intro h;exact H.trans h

theorem baur_smooth_state_mem {Ω:Set ℂ} {f:ℂ→ℂ} (hΩ:MeasurableSet Ω)
    (hf:BaurSmoothDirichlet Ω f):baurPlaneToLp f∈baurPhysicalState Ω := by
  rw [baur_state_iff_support]
  have H:=baur_plane_ToLp_ae (hf.1.continuous.memLp_of_hasCompactSupport hf.2.1)
  filter_upwards [ae_restrict_of_ae H,ae_restrict_mem hΩ.compl] with z hz hzc
  rw [hz]
  exact image_eq_zero_of_notMem_tsupport (fun he=>hzc (hf.2.2 he))

def baurMagValueGlobal (B:ℝ) (Ω:Set ℂ):baurMagH10Submodule B Ω→L[ℂ] BaurPlaneL2 :=
  (ContinuousLinearMap.fst ℂ BaurPlaneL2 (BaurPlaneL2×BaurPlaneL2)).comp (baurMagH10Submodule B Ω).subtypeL

theorem baur_mag_value_supported (B:ℝ) {Ω:Set ℂ} (hΩ:MeasurableSet Ω) (z:baurMagH10Submodule B Ω):
    baurMagValueGlobal B Ω z∈baurPhysicalState Ω := by
  have hclosed : IsClosed {x:BaurPlaneAmbient | x.1∈baurPhysicalState Ω} :=
    (baur_physical_state_closed Ω).preimage continuous_fst
  apply (closure_minimal (s:=baurMagCore B Ω) (t:={x:BaurPlaneAmbient|x.1∈baurPhysicalState Ω}) ?_ hclosed) z.2
  rintro _ ⟨f,hf,rfl⟩
  exact baur_smooth_state_mem hΩ hf

def baurMagStateValue (B:ℝ) {Ω:Set ℂ} (hΩ:MeasurableSet Ω):baurMagH10Submodule B Ω→L[ℂ] baurPhysicalState Ω :=
  (baurMagValueGlobal B Ω).codRestrict (baurPhysicalState Ω) (baur_mag_value_supported B hΩ)

theorem baur_mag_state_value_injective (B:ℝ) {Ω:Set ℂ} (hΩ:MeasurableSet Ω):
    Function.Injective (baurMagStateValue B hΩ) := by
  apply (injective_iff_map_eq_zero (baurMagStateValue B hΩ)).mpr
  intro z hz
  apply Subtype.ext
  exact baur_mag_graph_injective z.2 (congrArg Subtype.val hz)

theorem baur_mag_state_orthogonal_zero (B:ℝ) {Ω:Set ℂ} (hΩ:IsOpen Ω) (u:baurPhysicalState Ω)
    (hu:∀ z:baurMagH10Submodule B Ω,⟪baurMagStateValue B hΩ.measurableSet z,u⟫_ℂ=0):u=0 := by
  have hU:= (Lp.memLp (u:BaurPlaneL2)).locallyIntegrable (by norm_num)
  have hAE:∀ᵐ z:ℂ ∂volume,z∈Ω→(u:BaurPlaneL2) z=0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hU.locallyIntegrableOn _)
    intro φ hφ hφc hφs
    let f:ℂ→ℂ:=fun z=>(φ z:ℂ)
    have hfs:tsupport f⊆Ω := by
      have hsub:Function.support f⊆Function.support φ:=by
        intro z hz
        by_contra H
        exact hz (by simp [f,Function.notMem_support.mp H])
      exact (closure_mono hsub).trans hφs
    have hfc:HasCompactSupport f := hφc.of_isClosed_subset isClosed_closure (closure_mono (fun z hz=>by
      by_contra H;exact hz (by simp [f,Function.notMem_support.mp H])))
    have hf:BaurSmoothDirichlet Ω f := ⟨Complex.ofRealCLM.contDiff.comp hφ,hfc,hfs⟩
    let q:baurMagH10Submodule B Ω:=⟨baurMagGraph B f,subset_closure ⟨f,hf,rfl⟩⟩
    have H:=hu q
    change baurPlanePair φ (u:BaurPlaneL2)=0 at H
    rw [baur_plane_pair_integral hφ.continuous hφc] at H
    simpa only [Complex.real_smul] using H
  have hc:= (baur_state_iff_support Ω u.val).mp u.property
  have hc' := (ae_restrict_iff' hΩ.measurableSet.compl).mp hc
  apply Subtype.ext
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hAE,hc'] with z hz hz'
  by_cases h:z∈Ω
  · exact hz h
  · exact hz' h

theorem baur_mag_state_value_dense (B:ℝ) {Ω:Set ℂ} (hΩ:IsOpen Ω):
    DenseRange (baurMagStateValue B hΩ.measurableSet) := by
  let K:=(LinearMap.range (baurMagStateValue B hΩ.measurableSet).toLinearMap).topologicalClosure
  letI:CompleteSpace K:=(Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hK:Kᗮ=⊥:=by
    apply le_antisymm _ bot_le
    intro u hu
    apply (Submodule.mem_bot ℂ).mpr
    apply baur_mag_state_orthogonal_zero B hΩ
    intro z
    exact (K.mem_orthogonal _).mp hu _ (Submodule.le_topologicalClosure _ ⟨z,rfl⟩)
  have HK:=Submodule.orthogonal_eq_bot_iff.mp hK
  rw [denseRange_iff_closure_range]
  change (K:Set (baurPhysicalState Ω))=univ
  rw [HK]
  rfl

#print axioms baur_state_iff_support
#print axioms baur_mag_state_value_injective
#print axioms baur_mag_state_value_dense
end BaurAnnulus
