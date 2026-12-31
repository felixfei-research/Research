import EndoRectModeOrtho
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

abbrev EndoRectCompact (a b : ℝ) := ↥(Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b)
instance (a b : ℝ) : CompactSpace (EndoRectCompact a b) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

def endoRawCos (a b : ℝ) (k : ℤ×ℤ) (z : ℝ×ℝ) : ℝ :=
  Real.cos (endoFrequency a k.1*z.1)*Real.cos (endoFrequency b k.2*z.2)

theorem endo_rawCos_cont (a b : ℝ) (k : ℤ×ℤ) : Continuous (endoRawCos a b k) := by
  unfold endoRawCos; fun_prop

def endoCosCompact (a b : ℝ) (k : ℤ×ℤ) : C(EndoRectCompact a b,ℝ) :=
  ⟨fun z => endoRawCos a b k z.val, (endo_rawCos_cont a b k).comp continuous_subtype_val⟩

theorem endo_cos_product_to_sum (a b : ℝ) (i j : ℤ×ℤ) :
    endoCosCompact a b i * endoCosCompact a b j =
      (1/4:ℝ) • (endoCosCompact a b (i.1+j.1,i.2+j.2) +
        endoCosCompact a b (i.1+j.1,i.2-j.2) +
        endoCosCompact a b (i.1-j.1,i.2+j.2) +
        endoCosCompact a b (i.1-j.1,i.2-j.2)) := by
  ext z
  change endoRawCos a b i z.val * endoRawCos a b j z.val = (1/4:ℝ)*(
    endoRawCos a b (i.1+j.1,i.2+j.2) z.val+
    endoRawCos a b (i.1+j.1,i.2-j.2) z.val+
    endoRawCos a b (i.1-j.1,i.2+j.2) z.val+
    endoRawCos a b (i.1-j.1,i.2-j.2) z.val)
  unfold endoRawCos
  simp only [endoFrequency, Int.cast_add, Int.cast_sub]
  have H (L : ℝ) (x : ℝ) (m n : ℤ) :
      (((m:ℝ)+(n:ℝ))*Real.pi/L)*x = ((m:ℝ)*Real.pi/L)*x+((n:ℝ)*Real.pi/L)*x := by ring
  have H' (L : ℝ) (x : ℝ) (m n : ℤ) :
      (((m:ℝ)-(n:ℝ))*Real.pi/L)*x = ((m:ℝ)*Real.pi/L)*x-((n:ℝ)*Real.pi/L)*x := by ring
  simp only [H,H',Real.cos_add,Real.cos_sub]
  ring

def endoCosSpan (a b : ℝ) : Submodule ℝ C(EndoRectCompact a b,ℝ) :=
  Submodule.span ℝ (range (endoCosCompact a b))

theorem endo_cos_span_mode (a b : ℝ) (i : ℤ×ℤ) :
    endoCosCompact a b i ∈ endoCosSpan a b := Submodule.subset_span (mem_range_self _)

theorem endo_cos_span_mul_modes (a b : ℝ) (i j : ℤ×ℤ) :
    endoCosCompact a b i * endoCosCompact a b j ∈ endoCosSpan a b := by
  rw [endo_cos_product_to_sum]
  exact (endoCosSpan a b).smul_mem _ ((endoCosSpan a b).add_mem ((endoCosSpan a b).add_mem ((endoCosSpan a b).add_mem
    (endo_cos_span_mode _ _ _) (endo_cos_span_mode _ _ _)) (endo_cos_span_mode _ _ _)) (endo_cos_span_mode _ _ _))

theorem endo_cos_span_mul (a b : ℝ) {f g : C(EndoRectCompact a b,ℝ)}
    (hf : f ∈ endoCosSpan a b) (hg : g ∈ endoCosSpan a b) :
    f*g ∈ endoCosSpan a b := by
  apply Submodule.span_induction₂ ?Hs (by simp) (by simp) ?Hadd_l ?Hadd_r ?Hsmul_l ?Hsmul_r hf hg
  case Hs =>
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact endo_cos_span_mul_modes a b i j
  case Hadd_l => exact fun x y z _ _ _ hxz hyz => by simpa [add_mul] using (endoCosSpan a b).add_mem hxz hyz
  case Hadd_r => exact fun x y z _ _ _ hxy hxz => by simpa [mul_add] using (endoCosSpan a b).add_mem hxy hxz
  case Hsmul_l => exact fun r x y _ _ hxy => by simpa [smul_mul_assoc] using (endoCosSpan a b).smul_mem r hxy
  case Hsmul_r => exact fun r x y _ _ hxy => by simpa [mul_smul_comm] using (endoCosSpan a b).smul_mem r hxy

theorem endo_cos_span_one (a b : ℝ) : (1 : C(EndoRectCompact a b,ℝ)) ∈ endoCosSpan a b := by
  have H : endoCosCompact a b (0,0) = 1 := by ext z; simp [endoCosCompact,endoRawCos,endoFrequency]
  rw [←H]
  exact endo_cos_span_mode _ _ _

def endoCosAlgebra (a b : ℝ) : Subalgebra ℝ C(EndoRectCompact a b,ℝ) where
  carrier := endoCosSpan a b
  zero_mem' := (endoCosSpan a b).zero_mem
  one_mem' := endo_cos_span_one a b
  add_mem' := (endoCosSpan a b).add_mem
  mul_mem' := endo_cos_span_mul a b
  algebraMap_mem' := fun r => by
    rw [Algebra.algebraMap_eq_smul_one]
    change (r • (1 : C(EndoRectCompact a b,ℝ))) ∈ endoCosSpan a b
    exact (endoCosSpan a b).smul_mem r (endo_cos_span_one a b)
#print axioms endo_cos_span_mul
end EndoConnected
