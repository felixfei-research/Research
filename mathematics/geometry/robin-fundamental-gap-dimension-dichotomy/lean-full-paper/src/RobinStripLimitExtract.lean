import RobinStripSpectralGeometry
import RobinStripLimitContradiction
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 4500000
theorem strip_limit_extract (s:StripSpectralGeometry):Nonempty StripLimitData := by
  let d:=s.S.d
  have hI:= (localized_strip_pointwise d.s.K d.s.β d.s.hβ s.J s.a s.b s.hInterior s.hRoofPoint s.hFloorPoint).1
  have hM:∀ z∈limitStrip s.J s.a s.b,Tendsto (fun n=>localizedMode (d.s.K n) (d.s.β n) (d.s.hβ n) z) atTop (𝓝 (stripMode s.a s.b s.S.k z)):=by
    intro z hz
    exact localized_mode_limit d.s.K d.s.β d.s.hβ s.J s.a s.b s.S.k s.hRoofPoint s.hFloorPoint s.hFreq z hz.1
  obtain ⟨φ,A,hφ,hA⟩:=localized_mode_pair_readout d.s.K d.s.β d.s.hβ d.u d.V d.hV d.hRemLimit s.J s.a s.b s.S.k s.S.hK.1 s.S.hK.2 hI hM
  let S:=s.subseq φ hφ
  let D:=S.S.d
  obtain ⟨ψ,hψ,hAE⟩:=lp_joint_strong_ae_subseq volume D.M D.V D.hV
  let T:=S.subseq ψ hψ
  let Q:=T.S.d
  have hRank (i:Fin 2):∀ᵐ p:ℝ×ℝ ∂(volume:Measure (ℝ×ℝ)),Q.V i (stripCoordinates T.a T.b p)=stripProfile T.J T.a T.b T.S.k (Q.V i) p.1*stripCosCut T.S.k p.2:=by
    apply strip_rank_global T.J T.hJ.measurableSet T.a T.b T.S.k (Q.V i) (Lp.stronglyMeasurable _).measurable T.S.hK.1 T.S.hK.2 (A i)
    · filter_upwards [hA i] with x hx hJ
      exact (hx hJ).2
    · apply strip_mass_inside_support Q.s.K Q.s.β Q.s.hβ (fun n=>localizedLift (Q.s.K n) (Q.s.β n) (Q.s.hβ n) (Q.u n i)) T.J T.a T.b T.hInterior T.hRoofPoint T.hFloorPoint (Q.V i) _ (T.hOutside i)
      exact hAE.mono fun z hz=>hz i
  let C:=max (sqrt (1+π^2+2*divergentC)) (π^2+divergentC)
  have hC:0≤C:=(sqrt_nonneg _).trans (le_max_left _ _)
  obtain ⟨χ,P,hχ,hP,hPw⟩:=joint_global_both_weak (fun n=>localizedRegion (Q.s.K n) (Q.s.β n) (Q.s.hβ n)) (fun n i=>localizedLift (Q.s.K n) (Q.s.β n) (Q.s.hβ n) (Q.u n i)) C
    (fun n i=>(Q.hB n i).trans (le_max_left _ _))
  let F:=T.subseq χ hχ
  let E:=F.S.d
  refine ⟨{
    K:=E.s.K
    β:=E.s.β
    hβ:=E.s.hβ
    E:=E.E
    u:=E.u
    V:=E.V
    P:=P
    J:=F.J
    Jopen:=F.hJ
    Jconv:=F.hConv
    Jcore:=F.hCore
    a:=F.a
    b:=F.b
    p:=F.S.p
    k:=F.S.k
    e₀:=F.S.e₀
    q:=F.q
    C:=C
    Cnonneg:=hC
    pnonneg:=F.S.hp
    pLimit:=F.S.hP
    kBounds:=F.S.hK
    qmeas:=F.hqm
    qcont:=F.hqc
    hR:=E.s.hR
    hρ:=E.s.hρ
    hGap:=E.s.hGap
    hE0:=F.S.hE
    hO:=E.hO
    hEigen:=E.hEigen
    hMass:=E.hMass
    hBound:=fun n i=>(E.hB n i).trans (le_max_left _ _)
    hTrace:=fun n i=>(localized_trace_energy (E.s.K n) (E.s.hβ n) (E.s.hR n) (E.u n i) (E.hEigen n i) (E.hMass n i) (E.hE n i)).trans (le_max_right _ _)
    hV:=E.hV
    hP:=hPw
    hS:=F.hS
    hQ:=F.hQ
    hRoof:=F.hRoof
    hFloor:=F.hFloor
    hRank:=hRank
  }⟩
#print axioms strip_limit_extract
end RobinFull
