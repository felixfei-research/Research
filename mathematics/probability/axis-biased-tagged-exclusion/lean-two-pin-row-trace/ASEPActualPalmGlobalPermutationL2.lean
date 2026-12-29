import ASEPActualPalmFullPureSkewDecomposition
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualCloudPermutationLp (e:Site≃Site) (g:GlobalCloudL2):GlobalCloudL2:=
  ⟨actualCloudPermutation e g,memℓp_gen (by
    have hg:Summable (fun B:Finset Site=>‖g B‖^(2:ℝ)):=by
      exact (memℓp_gen_iff (p:=(2:ℝ≥0∞)) (by norm_num)).mp (lp.memℓp g)
    unfold actualCloudPermutation
    have h:Summable (fun B:Finset Site=>‖g ((actualCylinderCloudEquiv e.symm) B)‖^(2:ℝ)):=
      (actualCylinderCloudEquiv e.symm).summable_iff.mpr hg
    simpa only [ENNReal.toReal_ofNat] using h)⟩

theorem actualCloudPermutationLpNorm (e:Site≃Site) (g:GlobalCloudL2):
    ‖actualCloudPermutationLp e g‖=‖g‖:=by
  have h:=lp.norm_rpow_eq_tsum (p:=(2:ℝ≥0∞)) (by norm_num) (actualCloudPermutationLp e g)
  have hg:=lp.norm_rpow_eq_tsum (p:=(2:ℝ≥0∞)) (by norm_num) g
  norm_num at h hg
  change ‖actualCloudPermutationLp e g‖^2=∑'B:Finset Site,‖g ((actualCylinderCloudEquiv e.symm) B)‖^2 at h
  rw [(actualCylinderCloudEquiv e.symm).tsum_eq (fun B:Finset Site=>‖g B‖^2)] at h
  nlinarith only [h,hg,norm_nonneg (actualCloudPermutationLp e g),norm_nonneg g]

theorem actualCloudPermutationLpSub (e:Site≃Site) (f g:GlobalCloudL2):
    actualCloudPermutationLp e (f-g)=actualCloudPermutationLp e f-actualCloudPermutationLp e g:=by
  apply lp.ext;funext B
  rw [lp.coeFn_sub]
  change (f-g:GlobalCloudL2) (B.map e.symm.toEmbedding)=f (B.map e.symm.toEmbedding)-g (B.map e.symm.toEmbedding)
  rw [lp.coeFn_sub];rfl

theorem actualCloudPermutationLpComp (e d:Equiv.Perm Site) (g:GlobalCloudL2):
    actualCloudPermutationLp e (actualCloudPermutationLp d g)=actualCloudPermutationLp (e*d) g:=by
  apply lp.ext;funext B
  change g ((B.map e.symm.toEmbedding).map d.symm.toEmbedding)=g (B.map (e*d).symm.toEmbedding)
  congr 1
  rw [Finset.map_map]
  rfl

#print axioms actualCloudPermutationLpNorm
#print axioms actualCloudPermutationLpComp
end
end ASEPTwoPin
