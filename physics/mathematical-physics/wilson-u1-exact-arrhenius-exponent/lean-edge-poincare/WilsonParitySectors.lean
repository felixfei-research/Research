import WilsonParityObservable
import WilsonParityDensity
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace WilsonUpper
open Set Filter MeasureTheory WilsonTorus
open scoped BigOperators Topology

def binWidth (N : ℕ) : ℝ := 4*Real.pi/N

def parityBin (N : ℕ) (s : ℝ) : ℤ := ⌊s / binWidth N⌋ % (N:ℤ)

def parityDrift (N : ℕ) (k : ℤ) (odd : Bool) : ℝ :=
  -(k:ℝ)*binWidth N + if odd then 2*Real.pi else 0

theorem parityBin_mem (N : ℕ) (hN : 0<N) (s : ℝ) :
    parityBin N s ∈ Ico (0:ℤ) (N:ℤ) := by
  exact ⟨Int.emod_nonneg _ (by exact_mod_cast hN.ne'),Int.emod_lt_of_pos _ (by exact_mod_cast hN)⟩

theorem parityDrift_abs (N : ℕ) (hN : 0<N) (s : ℝ) (odd : Bool) :
    |parityDrift N (parityBin N s) odd| ≤ 4*Real.pi := by
  have hP : 0 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨h0,h1⟩ := parityBin_mem N hN s
  have A : (0:ℝ) ≤ (parityBin N s : ℤ) := by exact_mod_cast h0
  have B : ((parityBin N s : ℤ):ℝ) < (N:ℝ) := by exact_mod_cast h1
  have C : ((parityBin N s : ℤ):ℝ)*binWidth N ≤ 4*Real.pi := by
    calc
      _ ≤ (N:ℝ)*binWidth N := mul_le_mul_of_nonneg_right B.le (by unfold binWidth; positivity)
      _ = _ := by unfold binWidth; field_simp
  have D : 0 ≤ ((parityBin N s : ℤ):ℝ)*binWidth N := by unfold binWidth; positivity
  cases odd <;> simp only [parityDrift,Bool.false_eq_true,if_false,add_zero,if_true] <;>
    apply abs_le.mpr <;> constructor <;> linarith [Real.pi_pos]

theorem parityDrift_center (N : ℕ) (hN : 0<N) (s : ℝ) (odd : Bool) :
    ∃ q : ℤ, (odd = true → (-1:ℝ)^q = -1) ∧ (odd = false → (-1:ℝ)^q = 1) ∧
      s+parityDrift N (parityBin N s) odd -(q:ℝ)*(2*Real.pi) ∈ Ico 0 (binWidth N) := by
  have hP : 0 < (N:ℝ) := by exact_mod_cast hN
  have hW : 0 < binWidth N := by unfold binWidth; positivity
  let j : ℤ := ⌊s / binWidth N⌋
  let l : ℤ := j / (N:ℤ)
  let b : ℤ := if odd then 1 else 0
  refine ⟨2*l+b, ?_, ?_, ?_⟩
  · intro H; subst odd; norm_num [b, zpow_add₀, zpow_mul]
  · intro H; subst odd; norm_num [b, zpow_add₀, zpow_mul]
  · have hA := Int.floor_le (s/binWidth N)
    have hB := Int.lt_floor_add_one (s/binWidth N)
    have hS : (j:ℝ)*binWidth N ≤ s := (le_div_iff₀ hW).mp hA
    have hT : s < ((j:ℝ)+1)*binWidth N := (div_lt_iff₀ hW).mp hB
    have hJ : (parityBin N s : ℝ)+(N:ℝ)*(l:ℝ) = (j:ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv j (N:ℤ))
    have hNW : (N:ℝ)*binWidth N = 4*Real.pi := by unfold binWidth; field_simp
    have hLW : (N:ℝ)*(l:ℝ)*binWidth N = 4*Real.pi*(l:ℝ) := by
      rw [mul_right_comm,hNW]
    have he : s+parityDrift N (parityBin N s) odd - (((2*l+b : ℤ):ℝ))*(2*Real.pi)
        = s-(j:ℝ)*binWidth N := by
      rw [← hJ,add_mul,hLW]
      cases odd <;> simp [parityDrift,b] <;> ring
    rw [he]
    exact ⟨by linarith,by linarith⟩

#print axioms parityDrift_center
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open Set Filter MeasureTheory WilsonTorus
open scoped BigOperators Topology

def repPlaquetteSum (n : ℕ) (x : Rep n) :=
  ∑ i : Fin (plaqueCount n), x (Fin.castAdd 2 i)

def repDrift (n : ℕ) (d : ℝ) : Rep n := fun i =>
  if i.val < plaqueCount n then d/(plaqueCount n:ℝ) else 0

theorem repPlaquetteSum_shift (n : ℕ) (hm : 0 < plaqueCount n) (x : Rep n) (d : ℝ) :
    repPlaquetteSum n (x+repDrift n d) = repPlaquetteSum n x + d := by
  unfold repPlaquetteSum
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  congr 1
  have E (i : Fin (plaqueCount n)) : repDrift n d (Fin.castAdd 2 i) = d/(plaqueCount n:ℝ) :=
    if_pos i.isLt
  simp only [E,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h : (0:ℝ) < (plaqueCount n : ℝ) := by exact_mod_cast hm
  field_simp

theorem edge_observable_on_recentered_bin
    (n : ℕ) (d : ℝ) (hd : 0<d) (hp : 2*d<Real.pi)
    (x : Rep n) (a : Edge n → CircleAngle)
    (hq : edgeQuotient a = circleRep n x)
    (hinside : ∀ i : Fin (plaqueCount n), |x (Fin.castAdd 2 i)| ≤ Real.pi-2*d)
    (k : ℤ) (hclose : |repPlaquetteSum n x - (k:ℝ)*(2*Real.pi)| ≤ Real.pi-2*d) :
    parityObservable n d hd hp a = (-1 : ℝ)^k := by
  have hI (t : ℝ) (ht : |t| ≤ Real.pi-2*d) : t ∈ Ioc (-Real.pi) Real.pi := by
    obtain ⟨h1,h2⟩ := abs_le.mp ht
    exact ⟨by linarith,by linarith⟩
  have hp' (i : Fin (plaqueCount n)) :
      principalAngle (edgeCurl a ((Fintype.equivFin (independentPlaquette n)).symm i).val) =
      x (Fin.castAdd 2 i) := by
    have Q := congrFun hq (.inl ((Fintype.equivFin (independentPlaquette n)).symm i))
    change edgeCurl a ((Fintype.equivFin (independentPlaquette n)).symm i).val = _ at Q
    rw [Q,circleRep_left,principalAngle_of_rep _ (hI _ (hinside i))]
  have hp0 : principalAngle (edgeCurl a (0,0)) =
      (k:ℝ)*(2*Real.pi) - repPlaquetteSum n x := by
    rw [omitted_edgeCurl,hq,← rep_omitted]
    have E : omittedPlaquette (plaqueCount n) x = -repPlaquetteSum n x := rfl
    rw [E]
    have K : (((k:ℝ)*(2*Real.pi) : ℝ) : CircleAngle) = 0 := by
      rw [← zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero]
    have Z : ((-repPlaquetteSum n x : ℝ) : CircleAngle) =
        (((k:ℝ)*(2*Real.pi) - repPlaquetteSum n x : ℝ):CircleAngle) := by
      rw [AddCircle.coe_sub,K,zero_sub,AddCircle.coe_neg]
    rw [Z,principalAngle_of_rep _]
    apply hI
    rwa [abs_sub_comm]
  have sumSplit {f : Vertex n → ℝ} :
      ∑ p : Vertex n, f p = f (0,0) + ∑ j : independentPlaquette n, f j.val := by
    have E : (Finset.univ : Finset (Vertex n)) =
      insert (0,0) (Finset.univ.erase (0,0)) := (Finset.insert_erase (Finset.mem_univ _)).symm
    conv_lhs => rw [E,Finset.sum_insert (Finset.notMem_erase _ _)]
    congr 1
    exact Finset.sum_subtype _ (by simp) f
  refine parityObservable_sheet n d hd hp a ?_ k ?_
  · intro p
    by_cases h : p=(0,0)
    · subst p; rwa [hp0,abs_sub_comm]
    · let i := Fintype.equivFin (independentPlaquette n) ⟨p,h⟩
      have J := hp' i
      have E : ((Fintype.equivFin (independentPlaquette n)).symm i).val = p :=
        congrArg Subtype.val ((Fintype.equivFin (independentPlaquette n)).symm_apply_apply ⟨p,h⟩)
      rw [E] at J
      rw [J]
      exact hinside i
  · rw [sumSplit,hp0,← (Fintype.equivFin (independentPlaquette n)).symm.sum_comp]
    simp only [hp',repPlaquetteSum]
    ring

#print axioms edge_observable_on_recentered_bin
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open Set MeasureTheory
open scoped BigOperators ENNReal

variable {X : Type*} [MeasurableSpace X]
theorem finite_cover_heavy_cell (μ : Measure X) [IsProbabilityMeasure μ] {N : ℕ}
    (hN : 0<N) (U : Set X) (A : Fin N → Set X) (hU : U ⊆ ⋃ i, A i) :
    ∃ j, μ.real U / N ≤ μ.real (A j) := by
  have hμ := measure_mono (μ := μ) hU
  have H := hμ.trans (measure_iUnion_le A)
  rw [tsum_fintype] at H
  have HH := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top _ _) H
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)] at HH
  by_contra! h
  have J := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
    (fun i (_ : i ∈ Finset.univ) => h i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at J
  have hR : 0 < (N:ℝ) := by exact_mod_cast hN
  have Y := J.trans_le (show (N:ℝ)*(μ.real U/N) ≤ μ.real U by field_simp <;> rfl)
  exact (not_lt_of_ge HH) Y

#print axioms finite_cover_heavy_cell
end WilsonUpper
end
