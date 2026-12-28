import ASEPActualPalmPuncturedRayInvariant
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmGraphKernelPhysicalSwapInvariant (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2)
    (hf:(f,0)∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (i:Fin 4) (hi:0<p i):
    ∀x:Site,x≠0→x+actualPalmDirection (actualNearestTagKind i)≠0→∀C:Finset Site,
      f C=f (swapSet (squeezeSite x) (squeezeSite (x+actualPalmDirection (actualNearestTagKind i))) C):=by
  intro x hx hy C
  have h:=actualPalmClosedGraphExchangeBound ρ hρ hρ1 p hp hpos (f,0) hf i x hx hy C
  change p i*‖f (swapSet _ _ C)-f C‖^2≤ -8*(inner ℂ f (0:GlobalCloudL2)).re at h
  simp only [inner_zero_right,Complex.zero_re,mul_zero] at h
  have hz:‖f (swapSet (squeezeSite x) (squeezeSite (x+actualPalmDirection (actualNearestTagKind i))) C)-f C‖^2=0:=
    (by by_contra! hn; exact (not_lt_of_ge h) (mul_pos hi (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn))))
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero hz))).symm

theorem actualPalmGraphKernelConstants (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2)
    (hf:(f,0)∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (B:Finset Site) (hB:B.Nonempty):f B=0:=by
  obtain ⟨i,hi⟩:∃i:Fin 4,0<p i:=by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_nonpos (fun j _=>h j))) hpos
  have hh:=actualPalmGraphKernelPhysicalSwapInvariant ρ hρ hρ1 p hp hpos f hf i hi
  have hq:∃q:Site→+ℤ,q (actualPalmDirection (actualNearestTagKind i))=1:=by
    fin_cases i
    · exact ⟨AddMonoidHom.fst ℤ ℤ,rfl⟩
    · exact ⟨-(AddMonoidHom.fst ℤ ℤ),rfl⟩
    · exact ⟨AddMonoidHom.snd ℤ ℤ,rfl⟩
    · exact ⟨-(AddMonoidHom.snd ℤ ℤ),rfl⟩
  obtain ⟨q,hq⟩:=hq
  exact actualPalmPuncturedAxisInvariantZeros f _ q hq hh B hB

theorem actualPalmHilbertInvariantConstants (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2)
    (hf:∀t:ℝ,0≤t→actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp t f=f)
    (B:Finset Site) (hB:B.Nonempty):f B=0:=by
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  have hd:HasDerivWithinAt (fun t=>S.P t f) 0 (Set.Ici 0) 0:=
    (hasDerivWithinAt_const 0 (Set.Ici 0) f).congr (fun t ht=>hf t ht) (hf 0 le_rfl)
  have hc:=actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le p S
  have hmem:(f,0)∈(actualPalmCylinderGraph ρ p).topologicalClosure:=by
    rw [hc]
    exact (actualPalmIntegralGeneratorGraphDerivative S.P S.contract S.identity S.semigroup S.strongContinuous (f,0)).mpr hd
  exact actualPalmGraphKernelConstants ρ hρ hρ1 p hp hpos f hmem B hB

theorem actualPalmHilbertBothTimeInvariantConstants (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f r:GlobalCloudL2)
    (hf:∀t:ℝ,0≤t→actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp t f=f)
    (hr:∀t:ℝ,0≤t→actualPalmHilbertSemigroupReal ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp) t r=r)
    (B:Finset Site) (hB:B.Nonempty):f B=0∧r B=0:=
  ⟨actualPalmHilbertInvariantConstants ρ hρ hρ1 p hp hpos f hf B hB,
   actualPalmHilbertInvariantConstants ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp)
    (actualPalmReflectRatePositiveSum p hp hpos) r hr B hB⟩

#print axioms actualPalmGraphKernelConstants
#print axioms actualPalmHilbertBothTimeInvariantConstants
end
end ASEPTwoPin
