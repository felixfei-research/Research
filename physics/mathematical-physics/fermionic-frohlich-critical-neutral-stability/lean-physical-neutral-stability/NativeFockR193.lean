import NativeFockR191
noncomputable section
set_option maxHeartbeats 2200000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT

def physicalFlatSlot (n:ℕ):FlatPhonon (n+1)≃ᵐ (PhysSpace×FlatPhonon n):=
  (physicalPhononFlatEquiv (n+1)).symm.trans ((slot (0:Fin (n+1))).trans
    ((MeasurableEquiv.refl PhysSpace).prodCongr (physicalPhononFlatEquiv n)))

theorem physical_flat_slot_preserving (n:ℕ):
    MeasurePreserving (physicalFlatSlot n) volume ((volume:Measure PhysSpace).prod (volume:Measure (FlatPhonon n))):=
  ((physical_phonon_flat_preserving (n+1)).symm _).trans ((slot_mp 0).trans
    ((MeasurePreserving.id volume).prod (physical_phonon_flat_preserving n)))

theorem physical_flat_slot_inverse_apply (n:ℕ)(y:PhysSpace)(z:FlatPhonon n):
    (physicalFlatSlot n).symm (y,z)=physicalPhononFlatEquiv (n+1) (Fin.cons y ((physicalPhononFlatEquiv n).symm z)):=by
  change physicalPhononFlatEquiv (n+1) (Fin.insertNth (0:Fin (n+1)) y ((physicalPhononFlatEquiv n).symm z))=_
  rw [Fin.insertNth_zero]
  rfl

theorem physical_flat_slot_fst (n:ℕ)(y:PhysSpace)(z:Sector n):
     physicalFlatSlot n (physicalPhononFlatEquiv (n+1) (Fin.cons y z))=(y,physicalPhononFlatEquiv n z):=by
  have H:=physical_flat_slot_inverse_apply n y (physicalPhononFlatEquiv n z)
  rw [MeasurableEquiv.symm_apply_apply] at H
  rw [←H,MeasurableEquiv.apply_symm_apply]

theorem physical_cons_smooth (n:ℕ):ContDiff ℝ SmoothOrder (fun z:PhysSpace×Sector n=>(Fin.cons z.1 z.2:Sector (n+1))):=by
  apply contDiff_pi.mpr
  intro j
  refine Fin.cases ?_ (fun i=>?_) j
  · exact contDiff_fst
  · exact (contDiff_apply ℝ PhysSpace i).comp contDiff_snd

theorem physical_flat_slot_inverse_smooth (n:ℕ):ContDiff ℝ SmoothOrder (physicalFlatSlot n).symm:=by
  have h: (⇑(physicalFlatSlot n).symm)=(fun z:PhysSpace×FlatPhonon n=>physicalPhononFlatEquiv (n+1)
    (Fin.cons z.1 ((physicalPhononFlatEquiv n).symm z.2))):=by
    funext z
    exact physical_flat_slot_inverse_apply n z.1 z.2
  rw [h]
  exact (physical_phonon_flat_smooth (n+1)).comp ((physical_cons_smooth n).comp
    (contDiff_fst.prodMk ((physical_phonon_flat_inverse_smooth n).comp contDiff_snd)))

theorem physical_flat_slot_smooth (n:ℕ):ContDiff ℝ SmoothOrder (physicalFlatSlot n):=by
  have H(n:ℕ):ContDiff ℝ SmoothOrder (fun z:Sector (n+1)=>Fin.tail z):=by
    apply contDiff_pi.mpr
    intro j
    exact contDiff_apply ℝ PhysSpace j.succ
  change ContDiff ℝ SmoothOrder (fun z:FlatPhonon (n+1)=>
    ((physicalPhononFlatEquiv (n+1)).symm z 0,
    physicalPhononFlatEquiv n (Fin.tail ((physicalPhononFlatEquiv (n+1)).symm z))))
  exact ((contDiff_apply ℝ PhysSpace 0).comp (physical_phonon_flat_inverse_smooth (n+1))).prodMk
    ((physical_phonon_flat_smooth n).comp ((H n).comp (physical_phonon_flat_inverse_smooth (n+1))))

theorem physical_flat_slot_inner (n:ℕ)(y k:PhysSpace)(z p:FlatPhonon n):
    inner ℝ ((physicalFlatSlot n).symm (y,z)) ((physicalFlatSlot n).symm (k,p))=inner ℝ y k+inner ℝ z p:=by
  rw [physical_flat_slot_inverse_apply,physical_flat_slot_inverse_apply,physical_phonon_flat_inner,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  have H:=physical_phonon_flat_inner n ((physicalPhononFlatEquiv n).symm z) ((physicalPhononFlatEquiv n).symm p)
  rw [MeasurableEquiv.apply_symm_apply,MeasurableEquiv.apply_symm_apply] at H
  rw [←H]

theorem physical_flat_slot_dilation_factor (n:ℕ):
    physicalDilationFactor (FlatPhonon (n+1)) physicalMomentumScale=
      physicalDilationFactor PhysSpace physicalMomentumScale*physicalDilationFactor (FlatPhonon n) physicalMomentumScale:=by
  unfold physicalDilationFactor
  rw [physical_flat_phonon_dimension,physical_flat_phonon_dimension,show Module.finrank ℝ PhysSpace=3 by simp [PhysSpace]]
  rw [show 3*(n+1)=3+3*n by omega,pow_add,Real.sqrt_mul (pow_nonneg physical_momentum_scale_pos.le _)]

end NeutralFrohlichFock
