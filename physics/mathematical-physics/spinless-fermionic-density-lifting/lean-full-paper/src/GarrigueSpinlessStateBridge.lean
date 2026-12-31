import GarrigueActualGraphCLM

set_option maxHeartbeats 600000
noncomputable section
open scoped ENNReal ContDiff
open MeasureTheory Filter Set Topology
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {m d:ℕ} {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "V" => ActualSpinFibre (m+1) 0 K
local notation "Z" => ActualH1Ambient (m+1) d K
local notation "S" => ActualFermionState m d 0 K

def singletonSpinIn : K→L[ℝ] V := actualSpinSingle (actualAllOneSpin (m+1) 0)
def singletonSpinOut : V→L[ℝ] K := PiLp.proj 2 _ (actualAllOneSpin (m+1) 0)

theorem singletonSpin_out_in (v:K) : singletonSpinOut (m:=m) (singletonSpinIn v)=v := by
  unfold singletonSpinOut singletonSpinIn
  change actualSpinSingle (actualAllOneSpin (m+1) 0) v (actualAllOneSpin (m+1) 0)=v
  simp [actual_spin_single_apply]

theorem singletonSpin_in_out (v:V) : singletonSpinIn (singletonSpinOut v)=v := by
  apply PiLp.ext
  intro b
  have hb : b=actualAllOneSpin (m+1) 0 := by
    funext j
    apply Fin.ext
    have h := (b j).isLt
    omega
  subst b
  exact singletonSpin_out_in (m:=m) (singletonSpinOut v)

theorem singletonSpin_in_norm (v:K) : ‖singletonSpinIn (m:=m) v‖=‖v‖ :=
  actual_spin_single_norm _ _

theorem singletonSpin_out_norm (v:V) : ‖singletonSpinOut v‖=‖v‖ := by
  rw [←singletonSpin_in_norm (m:=m) (singletonSpinOut v),singletonSpin_in_out]

def ActualSpinlessState (m d:ℕ) (K:Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (Ω:Set (Fin (d+1)→ℝ)) :=
  {z:ActualH1Ambient (m+1) d K // z∈actualH1ZeroSet (actualPhysicalProductDomain (m+1) Ω) ∧
    (∫ x,‖z.1 x‖^2)=1 ∧ ∀ σ:Equiv.Perm (Fin (m+2)),∀ᵐ x ∂volume,
      z.1 (actualPhysicalPermute σ x)=actualRealPermutationSign σ • z.1 x}

instance {Ω:Set E} : TopologicalSpace (ActualSpinlessState m d K Ω) :=
  inferInstanceAs (TopologicalSpace {z:Z // _})

def spinlessToSingleton {Ω:Set E} (p:ActualSpinlessState m d K Ω) : S Ω := by
  refine ⟨actualGraphMap singletonSpinIn p.val,actualGraphMap_H1 _ p.property.1,?_,?_⟩
  · change (∫ x,‖(singletonSpinIn.compLp p.val.1) x‖^2)=1
    rw [integral_congr_ae ((singletonSpinIn (m:=m)).coeFn_compLp p.val.1 |>.mono fun x hx=>by
      change ‖(singletonSpinIn.compLp p.val.1) x‖^2=‖p.val.1 x‖^2
      rw [hx,singletonSpin_in_norm])]
    exact p.property.2.1
  · intro σ
    have h := singletonSpinIn (m:=m) |>.coeFn_compLp p.val.1
    filter_upwards [h,(actual_physical_permute_measure σ).quasiMeasurePreserving.ae h,p.property.2.2 σ] with x hx hσ hP
    intro b
    change (singletonSpinIn.compLp p.val.1) (actualPhysicalPermute σ x) (fun j=>b (σ j))=
      actualRealPermutationSign σ • (singletonSpinIn.compLp p.val.1) x b
    rw [hσ,hx,hP,map_smul]
    have hb : (fun j=>b (σ j))=b := by
      funext j
      apply Fin.ext
      have h1 := (b (σ j)).isLt
      have h2 := (b j).isLt
      omega
    rw [hb]
    rfl

def singletonToSpinless {Ω:Set E} (p:S Ω) : ActualSpinlessState m d K Ω := by
  refine ⟨actualGraphMap singletonSpinOut p.val,actualGraphMap_H1 _ p.property.1,?_,?_⟩
  · change (∫ x,‖(singletonSpinOut.compLp p.val.1) x‖^2)=1
    rw [integral_congr_ae ((singletonSpinOut (m:=m)).coeFn_compLp p.val.1 |>.mono fun x hx=>by
      change ‖(singletonSpinOut.compLp p.val.1) x‖^2=‖p.val.1 x‖^2
      rw [hx,singletonSpin_out_norm])]
    exact p.property.2.1
  · intro σ
    have h := singletonSpinOut (m:=m) |>.coeFn_compLp p.val.1
    filter_upwards [h,(actual_physical_permute_measure σ).quasiMeasurePreserving.ae h,p.property.2.2 σ] with x hx hσ hP
    change (singletonSpinOut.compLp p.val.1) (actualPhysicalPermute σ x)=
      actualRealPermutationSign σ • (singletonSpinOut.compLp p.val.1) x
    rw [hσ,hx]
    exact hP (actualAllOneSpin (m+1) 0)

theorem spinlessToSingleton_left_inv {Ω:Set E} (p:ActualSpinlessState m d K Ω) :
    singletonToSpinless (spinlessToSingleton p)=p := by
  apply Subtype.ext
  change actualGraphMap singletonSpinOut (actualGraphMap singletonSpinIn p.val)=p.val
  exact actualGraphMap_comp (N:=m+1) (d:=d) (H:=K) (K:=V) (singletonSpinIn (m:=m)) singletonSpinOut (singletonSpin_out_in (m:=m)) p.val

theorem singletonToSpinless_left_inv {Ω:Set E} (p:S Ω) :
    spinlessToSingleton (singletonToSpinless p)=p := by
  apply Subtype.ext
  change actualGraphMap singletonSpinIn (actualGraphMap singletonSpinOut p.val)=p.val
  exact actualGraphMap_comp (N:=m+1) (d:=d) (H:=V) (K:=K) singletonSpinOut (singletonSpinIn (m:=m)) (singletonSpin_in_out (m:=m)) p.val

theorem spinlessToSingleton_val {Ω:Set E} (p:ActualSpinlessState m d K Ω) :
    (spinlessToSingleton p).val=actualGraphMap singletonSpinIn p.val := rfl

theorem singletonToSpinless_val {Ω:Set E} (p:S Ω) :
    (singletonToSpinless p).val=actualGraphMap singletonSpinOut p.val := rfl

theorem spinlessToSingleton_strong {Ω:Set E} {p:ActualSpinlessState m d K Ω}
    (P:ℕ→ActualSpinlessState m d K Ω) (h:Tendsto (fun n=>(P n).val) atTop (𝓝 p.val)) :
    Tendsto (fun n=>(spinlessToSingleton (P n)).val) atTop (𝓝 (spinlessToSingleton p).val) := by
  simp only [spinlessToSingleton_val]
  have hc := actualGraphMap_continuous (N:=m+1) (d:=d) (H:=K) (K:=V) (singletonSpinIn (m:=m))
  exact hc.continuousAt.tendsto.comp h

theorem singletonToSpinless_strong {Ω:Set E} {p:S Ω}
    (P:ℕ→S Ω) (h:Tendsto (fun n=>(P n).val) atTop (𝓝 p.val)) :
    Tendsto (fun n=>(singletonToSpinless (P n)).val) atTop (𝓝 (singletonToSpinless p).val) := by
  simp only [singletonToSpinless_val]
  have hc := actualGraphMap_continuous (N:=m+1) (d:=d) (H:=V) (K:=K) (singletonSpinOut (m:=m))
  exact hc.continuousAt.tendsto.comp h

#print axioms singletonSpin_out_in
#print axioms singletonSpin_in_out
#print axioms singletonSpin_out_norm
#print axioms spinlessToSingleton_left_inv
#print axioms singletonToSpinless_left_inv
#print axioms spinlessToSingleton_strong
#print axioms singletonToSpinless_strong
end GarrigueFull
