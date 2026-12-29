import ASEPActualPalmFullRemovedRaisingPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def ActualCutoffNormVanishing (f:ℕ→ℕ→ℂ):Prop:=
  (∀i,Summable fun n=>‖f i n‖)∧Tendsto (fun i=>∑'n,‖f i n‖) atTop (𝓝 0)

theorem actualCutoffNormVanishingAdd (f g:ℕ→ℕ→ℂ)
    (hf:ActualCutoffNormVanishing f) (hg:ActualCutoffNormVanishing g):
    ActualCutoffNormVanishing (fun i n=>f i n+g i n):=by
  have hs (i:ℕ):Summable fun n=>‖f i n+g i n‖:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun n=>norm_add_le _ _) ((hf.1 i).add (hg.1 i))
  refine ⟨hs,?_⟩
  have ht:=hf.2.add hg.2
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro i;exact tsum_nonneg fun _=>norm_nonneg _
  · intro i
    change (∑' (n:ℕ),‖f i n+g i n‖)≤(∑'(n:ℕ),‖f i n‖)+(∑'(n:ℕ),‖g i n‖)
    rw [←(hf.1 i).tsum_add (hg.1 i)]
    exact (hs i).tsum_le_tsum (fun n=>norm_add_le _ _) ((hf.1 i).add (hg.1 i))

theorem actualCutoffNormVanishingScale (c:ℂ) (f:ℕ→ℕ→ℂ)
    (hf:ActualCutoffNormVanishing f):ActualCutoffNormVanishing (fun i n=>c*f i n):=by
  simp_rw [ActualCutoffNormVanishing,norm_mul]
  refine ⟨fun i=>(hf.1 i).mul_left _,?_⟩
  simp_rw [tsum_mul_left]
  simpa using tendsto_const_nhds.mul hf.2 (a:=‖c‖)

theorem actualCutoffNormVanishingOfEq (f g:ℕ→ℕ→ℂ) (he:∀i n,f i n=g i n)
    (hg:ActualCutoffNormVanishing g):ActualCutoffNormVanishing f:=by
  have H:f=g:=funext fun i=>funext (he i)
  rwa [H]

#print axioms actualCutoffNormVanishingAdd
#print axioms actualCutoffNormVanishingScale
#print axioms actualCutoffNormVanishingOfEq
end
end ASEPTwoPin
