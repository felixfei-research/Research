import BaurRellichScalar
noncomputable section
open Real Set Filter MeasureTheory FermionicCompactness
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

abbrev BaurConfigL2 := Lp ℝ 2 (volume:Measure BaurConfig)

def baurRellichReturn (g:BaurConfigL2):BaurPlaneL2 :=
  Complex.ofRealCLM.compLp (Lp.compMeasurePreserving baurRellichME.symm
    (baur_rellich_measure_preserving.symm baurRellichME) g)

theorem baur_rellich_return_cont:Continuous baurRellichReturn := by
  exact (Complex.ofRealCLM.compLpL 2 (volume:Measure ℂ)).continuous.comp
    (Lp.isometry_compMeasurePreserving (baur_rellich_measure_preserving.symm baurRellichME)).continuous

theorem baur_rellich_return_ae (P:ℂ→L[ℝ]ℝ) {f:ℂ→ℂ} (hf:MemLp f 2 volume):
    baurRellichReturn (baurRellichComponentLp P f hf)=ᵐ[volume] (fun z:ℂ=>(P (f z):ℂ)) := by
  let g:=baurRellichComponentLp P f hf
  let h:=baur_rellich_measure_preserving.symm baurRellichME
  let G:=Lp.compMeasurePreserving baurRellichME.symm h g
  have hG:=Lp.coeFn_compMeasurePreserving g h
  have hP:=((baur_rellich_component_memLp P hf).coeFn_toLp)
  have H:=h.quasiMeasurePreserving.ae hP
  have hC:=Complex.ofRealCLM.coeFn_compLp G
  filter_upwards [hG,H,hC] with z hz hzz hcz
  change Complex.ofRealCLM.compLp G z=_
  rw [hcz]
  change (G:ℂ→ℝ) z=g (baurRellichME.symm z) at hz
  rw [hz]
  change g (baurRellichME.symm z)=baurRellichComponent P f (baurRellichME.symm z) at hzz
  rw [hzz]
  change (P (f (baurRellichCLE (baurRellichCLE.symm z))):ℂ)=_
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem baur_rellich_reconstruct {f:ℂ→ℂ} (hf:MemLp f 2 volume):
    baurPlaneToLp f=baurRellichReturn (baurRellichComponentLp Complex.reCLM f hf)+
      Complex.I•baurRellichReturn (baurRellichComponentLp Complex.imCLM f hf) := by
  apply Lp.ext
  filter_upwards [baur_plane_ToLp_ae hf,baur_rellich_return_ae Complex.reCLM hf,baur_rellich_return_ae Complex.imCLM hf,
    Lp.coeFn_smul Complex.I (baurRellichReturn (baurRellichComponentLp Complex.imCLM f hf)),
    Lp.coeFn_add (baurRellichReturn (baurRellichComponentLp Complex.reCLM f hf))
      (Complex.I•baurRellichReturn (baurRellichComponentLp Complex.imCLM f hf))] with z hz hr hi hs ha
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ha hs
  rw [hz,ha,hs,hr,hi]
  change f z=(f z).re+Complex.I*(f z).im
  rw [mul_comm,Complex.re_add_im]

theorem baur_rellich_complex_subsequence (f:ℕ→ℂ→ℂ) (hf:∀ n,ContDiff ℝ 2 (f n)) (hc:∀ n,HasCompactSupport (f n))
    (A K R:ℝ) (hK:0≤K) (hR:0<R)
    (hMass:∀ n,∫ z:ℂ,‖f n z‖^2≤A)
    (hEnergy:∀ n,(∫ z:ℂ,‖baurPlaneD (f n) 1 z‖^2)+(∫ z:ℂ,‖baurPlaneD (f n) Complex.I z‖^2)≤K)
    (hSupport:∀ n z,R≤‖z‖→f n z=0):
    ∃ ψ:BaurPlaneL2,∃ φ:ℕ→ℕ,StrictMono φ∧Tendsto (fun n=>baurPlaneToLp (f (φ n))) atTop (𝓝 ψ) := by
  obtain ⟨r,φ,hφ,hr⟩:=baur_rellich_scalar_subsequence Complex.reCLM Complex.abs_re_le_norm f hf hc A K R hK hR hMass hEnergy hSupport
  obtain ⟨s,χ,hχ,hs⟩:=baur_rellich_scalar_subsequence Complex.imCLM Complex.abs_im_le_norm (f∘φ)
    (fun n=>hf (φ n)) (fun n=>hc (φ n)) A K R hK hR (fun n=>hMass (φ n)) (fun n=>hEnergy (φ n)) (fun n=>hSupport (φ n))
  have hr':=hr.comp hχ.tendsto_atTop
  have hR':=baur_rellich_return_cont.continuousAt.tendsto.comp hr'
  have hS':=baur_rellich_return_cont.continuousAt.tendsto.comp hs
  have hT:=hR'.add (tendsto_const_nhds (x:=Complex.I) |>.smul hS')
  refine ⟨baurRellichReturn r+Complex.I•baurRellichReturn s,φ∘χ,hφ.comp hχ,?_⟩
  convert hT using 1
  funext n
  exact baur_rellich_reconstruct ((hf (φ (χ n))).continuous.memLp_of_hasCompactSupport (hc (φ (χ n))))

#print axioms baur_rellich_return_ae
#print axioms baur_rellich_reconstruct
#print axioms baur_rellich_complex_subsequence
end BaurAnnulus
