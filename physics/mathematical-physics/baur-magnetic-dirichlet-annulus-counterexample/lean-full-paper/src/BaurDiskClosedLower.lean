import BaurDiskCoreClosure
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BigOperators
namespace BaurAnnulus
set_option maxHeartbeats 1800000

theorem baur_finite_punctured_common_bounds (B:ℝ) (hB:0<B) (β:ℝ) (k:ℕ)
    (F:Fin (k+1)→ℂ→ℂ) (hf:∀ i,BaurPuncturedDiskFunction B β (F i)):
    ∃ a b:ℝ,0<a ∧ a≤b ∧ b<β ∧
      (∀ i z,‖z‖≤actualRadius B a→F i z=0) ∧
      (∀ i z,actualRadius B b≤‖z‖→F i z=0) := by
  classical
  have H (i:Fin (k+1)):= (hf i).2.2
  choose a b ha hab hb hL hR using H
  let A:=Finset.univ.image a
  let D:=Finset.univ.image b
  have hA:A.Nonempty:=⟨a 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  have hD:D.Nonempty:=⟨b 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  let l:=A.min' hA
  let u:=D.max' hD
  have hl:∀ i,l≤a i:=fun i=>Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hu:∀ i,b i≤u:=fun i=>Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  obtain ⟨i,_,hi⟩:=Finset.mem_image.mp (Finset.min'_mem A hA)
  obtain ⟨j,_,hj⟩:=Finset.mem_image.mp (Finset.max'_mem D hD)
  have hl0:0<l:=by change 0<A.min' hA;rw [←hi];exact ha i
  have hlu:l≤u:=(hl 0).trans ((hab 0).trans (hu 0))
  have huβ:u<β:=by change D.max' hD<β;rw [←hj];exact hb j
  exact ⟨l,u,hl0,hlu,huβ,
    fun i z hz=>hL i z (hz.trans (actual_radius_monotone B hB (hl i))),
    fun i z hz=>hR i z ((actual_radius_monotone B hB (hu i)).trans hz)⟩

theorem baur_mag_mass_smul (c:ℂ) (z:BaurPlaneAmbient):
    baurMagMass (c•z)=‖c‖^2*baurMagMass z := by
  unfold baurMagMass
  change ‖c•z.1‖^2=_
  rw [norm_smul,mul_pow]

theorem baur_mag_energy_smul (c:ℂ) (z:BaurPlaneAmbient):
    baurMagEnergy (c•z)=‖c‖^2*baurMagEnergy z := by
  unfold baurMagEnergy
  change ‖c•z.2.1‖^2+‖c•z.2.2‖^2=_
  rw [norm_smul,norm_smul,mul_pow,mul_pow]
  ring

theorem baur_mag_mass_cont : Continuous baurMagMass := continuous_fst.norm.pow 2
theorem baur_mag_energy_cont : Continuous baurMagEnergy :=
  ((continuous_fst.comp continuous_snd).norm.pow 2).add ((continuous_snd.comp continuous_snd).norm.pow 2)

theorem baur_punctured_plane_unit_obstruction (B:ℝ) (hB:0<B) (k:ℕ) {β ν:ℝ}
    (E:ActualPositiveRadialEigen k β ν) (hν:ν≤1) (hE:E.v=baurKummer k ν)
    (Z:Fin (k+1)→BaurPlaneAmbient) (hZ:∀ i,Z i∈baurPuncturedDiskCore B β):
    ∃ c:Fin (k+1)→ℂ,‖c‖=1 ∧
      (B+2*B*ν)*baurMagMass (∑ i,c i•Z i)≤baurMagEnergy (∑ i,c i•Z i) := by
  choose F hF hG using hZ
  obtain ⟨a,b,ha,hab,hb,hL,hR⟩:=baur_finite_punctured_common_bounds B hB β k F hF
  have hf(i:Fin (k+1)):ContDiff ℝ 2 (F i):=(hF i).1.of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  obtain ⟨c,hc,H⟩:=baur_disk_punctured_n_plane_obstruction B hB k E hν hE ha hab hb F hf
    (fun i=>(hF i).2.1) hL hR
  simp_rw [hG] at H
  let d:=((‖c‖:ℂ)⁻¹)•c
  have hcN:0<‖c‖:=norm_pos_iff.mpr hc
  have hd:‖d‖=1:=by dsimp [d];rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hcN.le,inv_mul_cancel₀ hcN.ne']
  have hsum : (∑ i,d i • Z i)=((‖c‖:ℂ)⁻¹) • ∑ i,c i • Z i := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [d,mul_smul]
  refine ⟨d,hd,?_⟩
  rw [hsum,baur_mag_mass_smul,baur_mag_energy_smul]
  have H2:=mul_le_mul_of_nonneg_left H (sq_nonneg ‖(‖c‖:ℂ)⁻¹‖)
  linarith

theorem baur_disk_closed_n_plane_obstruction (B:ℝ) (hB:0<B) (k:ℕ) {β ν:ℝ}
    (hβ:0<β) (E:ActualPositiveRadialEigen k β ν) (hν:ν≤1) (hE:E.v=baurKummer k ν)
    (Z:Fin (k+1)→BaurPlaneAmbient) (hZ:∀ i,Z i∈baurMagH10 B (actualGeneralDiskDomain B β)):
    ∃ c:Fin (k+1)→ℂ,‖c‖=1 ∧
      (B+2*B*ν)*baurMagMass (∑ i,c i•Z i)≤baurMagEnergy (∑ i,c i•Z i) := by
  have H(i:Fin (k+1)):=mem_closure_iff_seq_limit.mp
    (show Z i∈closure (baurPuncturedDiskCore B β) from by rw [baur_disk_punctured_closure_eq B hB hβ];exact hZ i)
  choose A hA hLim using H
  have Hn(n:ℕ):∃ c:Fin (k+1)→ℂ,‖c‖=1 ∧
    (B+2*B*ν)*baurMagMass (∑ i,c i•A i n)≤baurMagEnergy (∑ i,c i•A i n) :=
    baur_punctured_plane_unit_obstruction B hB k E hν hE (fun i=>A i n) (fun i=>hA i n)
  choose C hC hIneq using Hn
  have hSphere(n:ℕ):C n∈Metric.sphere (0:Fin (k+1)→ℂ) 1:=by rw [Metric.mem_sphere,dist_zero_right,hC]
  obtain ⟨c,hc,φ,hφ,hCφ⟩:=
    (isCompact_sphere (0:Fin (k+1)→ℂ) 1).tendsto_subseq hSphere
  have hcn:‖c‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using hc
  have hlim : Tendsto (fun n=>∑ i,C (φ n) i • A i (φ n)) atTop (𝓝 (∑ i,c i • Z i)) := by
    apply tendsto_finset_sum
    intro i hi
    exact (tendsto_pi_nhds.mp hCφ i).smul ((hLim i).comp hφ.tendsto_atTop)
  have hLeft:=tendsto_const_nhds (x:=B+2*B*ν) |>.mul (baur_mag_mass_cont.continuousAt.tendsto.comp hlim)
  have hRight:=baur_mag_energy_cont.continuousAt.tendsto.comp hlim
  exact ⟨c,hcn,le_of_tendsto_of_tendsto hLeft hRight (Eventually.of_forall fun n=>hIneq (φ n))⟩

#print axioms baur_finite_punctured_common_bounds
#print axioms baur_punctured_plane_unit_obstruction
#print axioms baur_disk_closed_n_plane_obstruction
end BaurAnnulus
