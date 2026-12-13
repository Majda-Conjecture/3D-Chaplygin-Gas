import ChaplyginBlowup.SoundOrderedBoundedPath
import ChaplyginBlowup.SoundTimeSpatialJets
import ChaplyginBlowup.SoundMeanEnergy
import ChaplyginBlowup.PiolaCoefficientPerturbationJets
import ChaplyginBlowup.TimeContinuousLinearMapDerivative

/-! Actual coefficient derivatives of the mean equation on the closed
slab. The same base perturbation gives the principal multipliers,
the spatial lower multiplier, and both first time derivatives. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Mᵇ" => (Space →ᵇ (AcousticFibre →L[ℝ] AcousticFibre))

private def meanPrincipalUniform (Z : List (Fin 3) → Cᵇ) (rest : AcousticFibre)
    (i : Fin 3) (l : List Space) : Mᵇ :=
  (soundPrincipal (axis i)).compLeftContinuousBounded Space
    (BoundedContinuousFunction.const Space (if l = [] then rest else 0)+soundOrderedBoundedJet Z l)

private def meanLowerUniform (Z : List (Fin 3) → Cᵇ) (l : List Space) : Mᵇ :=
  ∑ i : Fin 3, ((soundPrincipal (axis i)).flip).compLeftContinuousBounded Space
    (soundOrderedBoundedJet Z (axis i::l))

private theorem meanPrincipalUniform_apply (Z : List (Fin 3) → Cᵇ)
    (hZ : ∀ l x, HasFDerivAt (Z l : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => Z (i::l) x)) x)
    (rest : AcousticFibre) (i : Fin 3) (l : List Space) (x : Space) :
    meanPrincipalUniform Z rest i l x =
      orderedDerivative l (soundPrincipal (axis i) ∘ (fun y => rest+Z [] y)) x := by
  have hC := soundSpatialJets_contDiff (fun l x => Z l x) hZ []
  change soundPrincipal (axis i) ((if l=[] then rest else 0)+soundOrderedBoundedJet Z l x) = _
  rw [orderedDerivative_map isOpen_univ l _ ((contDiff_const.add hC).contDiffOn) (mem_univ x),
    Function.comp_apply,
    orderedDerivative_add isOpen_univ l contDiffOn_const hC.contDiffOn (mem_univ x),
    soundOrderedBoundedJet_apply Z hZ]
  have hRest : orderedDerivative l (fun _ : Space => rest) x = if l=[] then rest else 0 := by
    cases l with
    | nil => rfl
    | cons d l =>
      rw [orderedDerivative_const_nonempty rest (d::l) (List.cons_ne_nil _ _),
        if_neg (List.cons_ne_nil _ _)] <;> rfl
  change soundPrincipal (axis i) ((if l=[] then rest else 0)+orderedDerivative l (Z [] : Space → AcousticFibre) x) =
    soundPrincipal (axis i) (orderedDerivative l (fun _ : Space => rest) x+
      orderedDerivative l (Z [] : Space → AcousticFibre) x)
  rw [hRest]

private theorem meanLowerUniform_apply (Z : List (Fin 3) → Cᵇ)
    (hZ : ∀ l x, HasFDerivAt (Z l : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => Z (i::l) x)) x)
    (l : List Space) (x : Space) :
    meanLowerUniform Z l x =
      orderedDerivative l
        (linearSoundLowerFromSpatialDerivative ∘ fderiv ℝ (Z [] : Space → AcousticFibre)) x := by
  have hC := soundSpatialJets_contDiff (fun l x => Z l x) hZ []
  have hDir (i : Fin 3) : ContDiff ℝ ∞ (directional (axis i) (Z [] : Space → AcousticFibre)) :=
    contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ hC.contDiffOn)
  let M (i : Fin 3) := (soundPrincipal (axis i)).flip ∘ directional (axis i) (Z [] : Space → AcousticFibre)
  have hRep : (linearSoundLowerFromSpatialDerivative ∘ fderiv ℝ (Z [] : Space → AcousticFibre)) =
      fun y => ∑ i : Fin 3, M i y := by
    funext y
    simp only [M,Function.comp_apply,linearSoundLowerFromSpatialDerivative,
      _root_.sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
      directional]
  rw [hRep,orderedDerivative_finset_sum isOpen_univ l Finset.univ M
    (fun i _ => ((soundPrincipal (axis i)).flip.contDiff.comp (hDir i)).contDiffOn) (mem_univ x)]
  let ev : Mᵇ →L[ℝ] (AcousticFibre →L[ℝ] AcousticFibre) := BoundedContinuousFunction.evalCLM ℝ x
  change ev (meanLowerUniform Z l) = _
  simp only [meanLowerUniform,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (soundPrincipal (axis i)).flip (soundOrderedBoundedJet Z (axis i::l) x) = _
  change _ = orderedDerivative l ((soundPrincipal (axis i)).flip ∘
    directional (axis i) (Z [] : Space → AcousticFibre)) x
  rw [orderedDerivative_map isOpen_univ l _ (hDir i).contDiffOn (mem_univ x),Function.comp_apply,
    orderedDerivative_directional isOpen_univ l (axis i) hC.contDiffOn (mem_univ x),
    soundOrderedBoundedJet_apply Z hZ] <;> rfl

set_option maxHeartbeats 850000 in
private theorem hasDerivWithinAt_meanPrincipalUniform {T : ℝ} (hT : 0 ≤ T)
    (Z D : List (Fin 3) → Trace T Cᵇ)
    (hTime : ∀ l (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT (Z l)) (D l t) (Icc 0 T) t)
    (i : Fin 3) (l : List Space) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => meanPrincipalUniform (fun k => Z k (projIcc 0 T hT s)) soundRest i l)
      (meanPrincipalUniform (fun k => D k t) 0 i l) (Icc 0 T) t := by
  let C : Cᵇ →L[ℝ] Mᵇ := (soundPrincipal (axis i)).compLeftContinuousBounded Space
  let c : Cᵇ := BoundedContinuousFunction.const Space (if l=[] then soundRest else 0)
  let f (s : ℝ) : Cᵇ := soundOrderedBoundedJet (fun k => Z k (projIcc 0 T hT s)) l
  let g : Cᵇ := soundOrderedBoundedJet (fun k => D k t) l
  have hf : HasDerivWithinAt f g (Icc 0 T) t :=
    hasDerivWithinAt_soundOrderedBoundedJet hT Z (fun k s => D k s) hTime l t
  have hZero : meanPrincipalUniform (fun k => D k t) 0 i l = C g := by
    change C (BoundedContinuousFunction.const Space (if l=[] then (0:AcousticFibre) else 0)+g) = C g
    rw [ite_self,show BoundedContinuousFunction.const Space (0:AcousticFibre) = 0 from rfl,zero_add]
  rw [hZero]
  change HasDerivWithinAt (C ∘ fun s => c+f s) (C g) (Icc 0 T) t
  let A := soundPrincipal (axis i)
  refine hasDerivWithinAt_postcomp_of_linear_bound (K := ‖A‖) (fun x => C x) ?_ ?_ ?_
    (hasDerivWithinAt_const_add_tvs hf c)
  · intro x y
    apply BoundedContinuousFunction.ext
    intro z
    exact A.map_sub (x z) (y z)
  · intro a x
    apply BoundedContinuousFunction.ext
    intro z
    exact A.map_smul a (x z)
  · intro x
    apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mpr
    intro y
    change ‖A (x y)‖ ≤ ‖A‖*‖x‖
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm y) (norm_nonneg A))

set_option maxHeartbeats 850000 in
private theorem hasDerivWithinAt_meanLowerUniform {T : ℝ} (hT : 0 ≤ T)
    (Z D : List (Fin 3) → Trace T Cᵇ)
    (hTime : ∀ l (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT (Z l)) (D l t) (Icc 0 T) t)
    (l : List Space) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => meanLowerUniform (fun k => Z k (projIcc 0 T hT s)) l)
      (meanLowerUniform (fun k => D k t) l) (Icc 0 T) t := by
  let M (i : Fin 3) : Cᵇ →L[ℝ] Mᵇ := (soundPrincipal (axis i)).flip.compLeftContinuousBounded Space
  let f (i : Fin 3) (s : ℝ) : Cᵇ := soundOrderedBoundedJet (fun k => Z k (projIcc 0 T hT s)) (axis i::l)
  let g (i : Fin 3) : Cᵇ := soundOrderedBoundedJet (fun k => D k t) (axis i::l)
  have h (i : Fin 3) : HasDerivWithinAt (M i ∘ f i) (M i (g i)) (Icc 0 T) t := by
    have hi : HasDerivWithinAt (f i) (g i) (Icc 0 T) t :=
      hasDerivWithinAt_soundOrderedBoundedJet hT Z (fun k s => D k s) hTime (axis i::l) t
    let A := (soundPrincipal (axis i)).flip
    refine hasDerivWithinAt_postcomp_of_linear_bound (K := ‖A‖) (fun x => M i x) ?_ ?_ ?_ hi
    · intro x y
      apply BoundedContinuousFunction.ext
      intro z
      exact A.map_sub (x z) (y z)
    · intro a x
      apply BoundedContinuousFunction.ext
      intro z
      exact A.map_smul a (x z)
    · intro x
      apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mpr
      intro y
      change ‖A (x y)‖ ≤ ‖A‖*‖x‖
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm y) (norm_nonneg A))
  change HasDerivWithinAt (fun s => ∑ i : Fin 3, (M i ∘ f i) s) (∑ i : Fin 3, M i (g i)) (Icc 0 T) t
  exact HasDerivWithinAt.fun_sum (F := Mᵇ) (u := univ)
    (A := fun i => M i ∘ f i) (A' := fun i => M i (g i)) (s := Icc 0 T) (x := (t:ℝ))
    (fun i _ => h i)

set_option maxHeartbeats 3500000 in
theorem exists_meanSoundCoefficient_uniformTraces {T : ℝ} (hT : 0 < T)
    (Z D : List (Fin 3) → Trace T Cᵇ)
    (hSpace : ∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => Z (i::l) t x)) x)
    (hTime : ∀ l (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (Z l)) (D l t) (Icc 0 T) t) :
    let I := Icc (0:ℝ) T
    let W (t : I) (x : Space) := soundRest+Z [] t x
    let D₀ (t : I) : Space → AcousticFibre := D [] t
    ∃ (A A' : Fin 3 → List Space → Trace T Mᵇ) (B B' : List Space → Trace T Mᵇ),
      (∀ i l t x, A i l t x = orderedDerivative l (soundPrincipal (axis i) ∘ W t) x ∧
        A' i l t x = orderedDerivative l (soundPrincipal (axis i) ∘ D₀ t) x) ∧
      (∀ l t x, B l t x = orderedDerivative l
          (linearSoundLowerFromSpatialDerivative ∘ fderiv ℝ (W t)) x ∧
        B' l t x = orderedDerivative l
          (linearSoundLowerFromSpatialDerivative ∘ fderiv ℝ (D₀ t)) x) ∧
      (∀ i l (t : I), HasDerivWithinAt (traceExtension hT.le (A i l)) (A' i l t) I t) ∧
      ∀ l (t : I), HasDerivWithinAt (traceExtension hT.le (B l)) (B' l t) I t := by
  intro I W D₀
  have hA (U : List (Fin 3) → Trace T Cᵇ) (rest : AcousticFibre) (i : Fin 3) (l : List Space) :
      Continuous (fun t : I => meanPrincipalUniform (fun k => U k t) rest i l) :=
    ((soundPrincipal (axis i)).compLeftContinuousBounded Space).continuous.comp
      ((continuous_soundOrderedBoundedJet (fun k t => U k t) (fun k => (U k).continuous) l).const_add _)
  have hB (U : List (Fin 3) → Trace T Cᵇ) (l : List Space) :
      Continuous (fun t : I => meanLowerUniform (fun k => U k t) l) := by
    unfold meanLowerUniform
    exact continuous_finsetSum _ fun i _ => ((soundPrincipal (axis i)).flip.compLeftContinuousBounded Space).continuous.comp
      (continuous_soundOrderedBoundedJet (fun k t => U k t) (fun k => (U k).continuous) (axis i::l))
  let A (i : Fin 3) (l : List Space) : Trace T Mᵇ :=
    ⟨fun t => meanPrincipalUniform (fun k => Z k t) soundRest i l,hA Z soundRest i l⟩
  let A' (i : Fin 3) (l : List Space) : Trace T Mᵇ :=
    ⟨fun t => meanPrincipalUniform (fun k => D k t) 0 i l,hA D 0 i l⟩
  let B (l : List Space) : Trace T Mᵇ :=
    ⟨fun t => meanLowerUniform (fun k => Z k t) l,hB Z l⟩
  let B' (l : List Space) : Trace T Mᵇ :=
    ⟨fun t => meanLowerUniform (fun k => D k t) l,hB D l⟩
  have hDS (l : List (Fin 3)) (t : I) (x : Space) :=
    hasFDerivAt_soundTimeJet_spatial hT Z (fun k s => D k s) hSpace hTime l t x
  refine ⟨A,A',B,B',?_,?_,?_,?_⟩
  · intro i l t x
    refine ⟨meanPrincipalUniform_apply _ (fun j y => hSpace j t y) soundRest i l x,?_⟩
    simpa only [A',ContinuousMap.coe_mk,zero_add,D₀] using
      meanPrincipalUniform_apply _ (fun j y => hDS j t y) 0 i l x
  · intro l t x
    have he : fderiv ℝ (W t) = fderiv ℝ (Z [] t : Space → AcousticFibre) :=
      funext fun y => ((hSpace [] t y).const_add soundRest).fderiv.trans (hSpace [] t y).fderiv.symm
    rw [he]
    exact ⟨meanLowerUniform_apply _ (fun j y => hSpace j t y) l x,
      meanLowerUniform_apply _ (fun j y => hDS j t y) l x⟩
  · intro i l t
    exact hasDerivWithinAt_meanPrincipalUniform hT.le Z D hTime i l t
  · intro l t
    exact hasDerivWithinAt_meanLowerUniform hT.le Z D hTime l t

end ChaplyginBlowup.Acoustic
