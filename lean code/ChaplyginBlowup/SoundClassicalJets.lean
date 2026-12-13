import ChaplyginBlowup.CylindricalJets
import ChaplyginBlowup.SoundJetFormula

/-! Exact spatial jets of a classical sound-speed solution satisfy
the same quadratic time equations as the limiting jets. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

def soundSpatialAxis (i : Fin 3) : SpaceTime := (0,axis i)

def classicalSoundJet (s : Set SpaceTime) (U : SpaceTime → AcousticFibre)
    (l : List (Fin 3)) := orderedDerivativeWithin s (l.map soundSpatialAxis) U

theorem classicalSoundJet_eq_slice {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {U : SpaceTime → AcousticFibre} (hU : ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Space)))
    {t : ℝ} (ht : t ∈ I) (x : Space) (l : List (Fin 3)) :
    classicalSoundJet (I ×ˢ (univ : Set Space)) U l (t,x) =
      orderedDerivative (l.map axis) (fun y => U (t,y)) x := by
  change orderedDerivativeWithin (I ×ˢ (univ : Set Space))
    (l.map fun i => (0,axis i)) U (t,x) = _
  rw [show (l.map fun i => (0,axis i)) = (l.map axis).map
    (fun d => ((0:ℝ),d)) by simp only [List.map_map,Function.comp_def]]
  exact orderedDerivativeWithin_spaceSlice hI hU ht (l.map axis) x

private theorem orderedDerivative_append (a b : List SpaceTime) (U : SpaceTime → AcousticFibre) :
    orderedDerivative (a ++ b) U = orderedDerivative a (orderedDerivative b U) := by
  induction a with
  | nil => rfl
  | cons d a ih => simp only [List.cons_append,orderedDerivative,ih]

private theorem orderedDerivative_const (d : SpaceTime) (l : List SpaceTime) (a : AcousticFibre) :
    orderedDerivative (d :: l) (fun _ : SpaceTime => a) = 0 := by
  induction l generalizing d with
  | nil =>
    funext z
    simp [orderedDerivative,directional]
  | cons e l ih =>
    rw [orderedDerivative,ih e]
    funext z
    simp [directional]

set_option maxHeartbeats 9700000 in
private theorem orderedDerivative_sound_time {O : Set SpaceTime} (hO : IsOpen O)
    {U : SpaceTime → AcousticFibre} (hU : ContDiffOn ℝ ∞ U O)
    (hEq : EqOn (directional (1,0) U) (fun z => ∑ i : Fin 3,
      soundPrincipal (axis i) (soundRest+U z) (directional (soundSpatialAxis i) U z)) O)
    (l : List (Fin 3)) (z : SpaceTime) (hz : z ∈ O) :
    directional (1,0) (orderedDerivative (l.map soundSpatialAxis) U) z =
      soundPhysicalRHS l (fun j => orderedDerivative (j.map soundSpatialAxis) U z) := by
  let A (i : Fin 3) (w : SpaceTime) := soundPrincipal (axis i) (soundRest+U w)
  let B (i : Fin 3) := directional (soundSpatialAxis i) U
  let J (j : List (Fin 3)) := orderedDerivative (j.map soundSpatialAxis) U z
  have hA (i : Fin 3) : ContDiffOn ℝ ∞ (A i) O :=
    (soundPrincipal (axis i)).contDiff.comp_contDiffOn (contDiffOn_const.add hU)
  have hB (i : Fin 3) : ContDiffOn ℝ ∞ (B i) O := directional_contDiffOn hO _ hU
  have hConst : ContDiffOn ℝ ∞ (fun _ : SpaceTime => soundRest) O := contDiffOn_const
  have hCoef (i : Fin 3) (j : List (Fin 3)) :
      orderedDerivative (j.map soundSpatialAxis) (A i) z =
        soundPrincipal (axis i) ((if j = [] then soundRest else 0)+J j) := by
    cases j with
    | nil => rfl
    | cons e j =>
      change orderedDerivative ((e :: j).map soundSpatialAxis)
        (soundPrincipal (axis i) ∘ fun w => soundRest+U w) z = _
      rw [orderedDerivative_map hO _ _ (hConst.add hU) hz]
      change soundPrincipal (axis i) (orderedDerivative ((e :: j).map soundSpatialAxis)
        (fun w => soundRest+U w) z) = _
      rw [orderedDerivative_add hO _ hConst hU hz]
      simp only [List.map_cons,orderedDerivative_const,Pi.zero_apply,List.cons_ne_nil,if_false,J]
  have hJet (i : Fin 3) (j : List (Fin 3)) :
      orderedDerivative (j.map soundSpatialAxis) (B i) z = J (j ++ [i]) := by
    simp only [J,List.map_append,List.map_cons,List.map_nil,orderedDerivative_append,B]
    rfl
  have hOne (i : Fin 3) :
      orderedDerivative (l.map soundSpatialAxis) (fun w => A i w (B i w)) z =
        soundPhysicalDirection i l J := by
    have hSum := orderedCommutator_eq_sum hO (l.map soundSpatialAxis) (hA i) (hB i) hz
    change orderedCommutator (l.map soundSpatialAxis) (A i) (B i) z =
      ((commutatorPartitions (l.map soundSpatialAxis)).map _).sum at hSum
    rw [commutatorPartitions_map_eq,List.map_map] at hSum
    calc
      _ = A i z (orderedDerivative (l.map soundSpatialAxis) (B i) z) +
          orderedCommutator (l.map soundSpatialAxis) (A i) (B i) z := by
        unfold orderedCommutator
        abel
      _ = _ := by
        rw [hSum,hJet,soundPhysicalDirection]
        change soundJetProduct i [] l J +
          ((commutatorPartitions l).map _).sum = _
        congr 1
        congr 1
        apply List.map_congr_left
        intro p _
        simp only [Function.comp_def,hCoef,hJet,soundJetProduct]
  change _ = ∑ i : Fin 3, soundPhysicalDirection i l J
  rw [← orderedDerivative_directional hO _ _ hU hz,orderedDerivative_congr hO _ hEq hz,
    orderedDerivative_finset_sum hO _ Finset.univ (fun i w => A i w (B i w))
      (fun i _ => (hA i).clm_apply (hB i)) hz]
  exact Finset.sum_congr rfl fun i _ => hOne i

set_option maxHeartbeats 9800000 in
theorem hasFDerivWithinAt_classicalSoundJet {T : ℝ} (hT : 0 < T)
    {U : SpaceTime → AcousticFibre} :
    let S := Ico (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ U S →
    EqOn (directional (1,0) U) (fun z => ∑ i : Fin 3,
      soundPrincipal (axis i) (soundRest+U z) (directional (soundSpatialAxis i) U z)) O →
    ∀ l z, z ∈ S → HasFDerivWithinAt (classicalSoundJet S U l)
      (soundJetDifferential l (fun j => classicalSoundJet S U j z)) S z := by
  intro S O hU hEq l z hz
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Ico_self Subset.rfl
  have hClos : S ⊆ closure O := by
    rw [show O = Ioo (0:ℝ) T ×ˢ (univ : Set Space) from rfl,closure_prod_eq,
      closure_Ioo hT.ne,closure_univ]
    exact prod_mono Ico_subset_Icc_self Subset.rfl
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  let J := classicalSoundJet S U
  have hC (j : List (Fin 3)) : ContDiffOn ℝ ∞ (J j) S :=
    orderedDerivativeWithin_contDiffOn hS hU _
  let D (w : SpaceTime) := fderivWithin ℝ (J l) S w
  have hDT : EqOn (fun w => D w (1,0))
      (fun w => soundPhysicalRHS l (fun j => J j w)) S := by
    apply Set.EqOn.of_subset_closure _ ((hC l).continuousOn_fderivWithin hS (by simp) |>.clm_apply
      continuousOn_const) _ hOS hClos
    · intro w hw
      have hNear : S ∈ 𝓝 w := Filter.mem_of_superset (hO.mem_nhds hw) hOS
      have hJ (j : List (Fin 3)) :
          EqOn (J j) (orderedDerivative (j.map soundSpatialAxis) U) O :=
        orderedDerivativeWithin_eqOn_open hO hOS _ U
      have he : J l =ᶠ[𝓝 w] orderedDerivative (l.map soundSpatialAxis) U :=
        Filter.mem_of_superset (hO.mem_nhds hw) (hJ l)
      change D w (1,0) = soundPhysicalRHS l (fun j => J j w)
      rw [show D w = fderiv ℝ (J l) w from fderivWithin_of_mem_nhds hNear,
        he.fderiv_eq (𝕜 := ℝ)]
      change directional (1,0) (orderedDerivative (l.map soundSpatialAxis) U) w = _
      rw [orderedDerivative_sound_time hO (hU.mono hOS) hEq l w hw]
      congr 1
      funext j
      exact (hJ j hw).symm
    · exact (contDiffOn_soundPhysicalRHS J hC l).continuousOn
  have hDX : (D z).comp (inr ℝ ℝ Space) =
      soundSpatialDifferential (fun i => J (i :: l) z) :=
    soundSpatialDifferential_eq_of_axes _ _ fun i => rfl
  have hD : D z = soundJetDifferential l (fun j => J j z) := by
    apply ContinuousLinearMap.ext
    intro w
    have hx : D z (0,w.2) = soundSpatialDifferential (fun i => J (i :: l) z) w.2 :=
      congrArg (fun L : Space →L[ℝ] AcousticFibre => L w.2) hDX
    have ht : D z (1,0) = soundPhysicalRHS l (fun j => J j z) := hDT hz
    have hs : w.1 • ((1:ℝ),(0:Space)) + (0,w.2) = w := by
      simp only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,smul_zero,add_zero,zero_add,
        Prod.eta]
    calc
      D z w = D z (w.1 • ((1:ℝ),(0:Space)) + (0,w.2)) := (congrArg (D z) hs).symm
      _ = _ := by
        rw [map_add,map_smul,ht,hx]
        simp only [soundJetDifferential,add_apply,smulRight_apply,comp_apply] <;> rfl
  exact hD ▸ ((hC l).differentiableOn (by simp) z hz).hasFDerivWithinAt

end ChaplyginBlowup.Acoustic
