import ChaplyginBlowup.SoundPhysicalSmooth
import ChaplyginBlowup.SoundSpeed

/-! Recover the two pointwise equations in the original sound and velocity
variables, with the actual right derivative at the initial time. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped Topology BoundedContinuousFunction RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Newtonian

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

private def soundEval (x : Space) : Cᵇ →L[ℝ] AcousticFibre :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun f => (f.norm_coe_le_norm x).trans_eq (one_mul _).symm)

set_option maxHeartbeats 12500000 in
theorem soundEquations_of_physicalJets {T : ℝ} (hT : 0 ≤ T) :
    let I := Icc (0:ℝ) T
    ∀ Z : List (Fin 3) → C(I,Cᵇ),
      (∀ t x, HasFDerivAt (Z [] t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z [i] t x)) x) →
      (∃ D : I → Cᵇ,
        (∀ t x, D t x = soundPhysicalRHS [] (fun j => Z j t x)) ∧
        ∀ t : I, HasDerivWithinAt (fun s => Z [] (projIcc 0 T hT s)) (D t) I t) →
      SoundEquations (fun t x => (Z [] (projIcc 0 T hT t) x).snd)
        (fun t x => 1+(Z [] (projIcc 0 T hT t) x).fst) T := by
  intro I Z hSpace hTime
  obtain ⟨D,hD,hDer⟩ := hTime
  intro t ht x
  let t' : I := ⟨t,ht.1,ht.2.le⟩
  let F (s : ℝ) (y : Space) := Z [] (projIcc 0 T hT s) y
  let c (s : ℝ) (y : Space) := 1+(F s y).fst
  let v (s : ℝ) (y : Space) := (F s y).snd
  let W (i : Fin 3) := Z [i] t' x
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Q := WithLp.sndL 2 ℝ ℝ Space
  let A := soundSpatialDifferential W
  have ht' : projIcc 0 T hT t = t' := projIcc_of_mem hT t'.property
  have hN : I =ᶠ[𝓝 t] Ici 0 := by
    filter_upwards [Iio_mem_nhds ht.2] with s hs
    exact propext ⟨fun h => h.1,fun h => ⟨h,hs.le⟩⟩
  have hDE : HasDerivWithinAt (fun s => F s x) (D t' x) (Ici 0) t := by
    have h := (hDer t').congr_set hN
    exact (soundEval x).hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt t h (mapsTo_univ _ _)
  have hT₀ : UniqueDiffWithinAt ℝ (Ici 0 : Set ℝ) t := (uniqueDiffOn_Ici _ t ht.1)
  have htc : derivWithin (fun s => c s x) (Ici 0) t = (D t' x).fst := by
    have h := P.hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt t hDE (mapsTo_univ _ _)
    exact (h.const_add (1:ℝ)).derivWithin hT₀
  have htv : derivWithin (fun s => v s x) (Ici 0) t = (D t' x).snd :=
    (Q.hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt t hDE
      (mapsTo_univ _ _)).derivWithin hT₀
  have hX : HasFDerivAt (F t) A x := by simpa only [F,ht',A,W] using hSpace t' x
  have hxc : fderiv ℝ (c t) x = P.comp A := ((P.hasFDerivAt.comp x hX).const_add (1:ℝ)).fderiv
  have hxv : fderiv ℝ (v t) x = Q.comp A := (Q.hasFDerivAt.comp x hX).fderiv
  have hDiv : divergence (v t) x = ∑ i : Fin 3, (W i).snd i := by
    simp only [divergence,hxv,comp_apply,A,soundSpatialDifferential_axis,Q,WithLp.sndL_apply]
  have hGrad : ∑ i : Fin 3, (W i).fst • axis i = gradient (c t) x := by
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (gradient (c t) x)]
    apply Finset.sum_congr rfl
    intro i _
    have hg : ⟪gradient (c t) x,axis i⟫ = fderiv ℝ (c t) x (axis i) := inner_gradient_left
    have he : fderiv ℝ (c t) x (axis i) = (W i).fst := by
      rw [hxc, comp_apply]
      change P (soundSpatialDifferential W (axis i)) = (W i).fst
      rw [soundSpatialDifferential_axis]
      rfl
    rw [he, inner_axis] at hg
    simpa only [axis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (congrArg (fun a : ℝ => a • axis i) hg.symm)
  have hCv : fderiv ℝ (c t) x (v t x) = ∑ i : Fin 3, v t x i * (W i).fst := by
    simp only [hxc,comp_apply,A,soundSpatialDifferential_apply,map_sum,map_smul,P,
      WithLp.fstL_apply,smul_eq_mul]
  have hVv : fderiv ℝ (v t) x (v t x) = ∑ i : Fin 3, (v t x i) • (W i).snd := by
    simp only [hxv,comp_apply,A,soundSpatialDifferential_apply,map_sum,map_smul,Q,WithLp.sndL_apply]
  have hS : (soundRest+Z [] t' x).fst = c t x ∧ (soundRest+Z [] t' x).snd = v t x := by
    change (soundRest+Z [] t' x).fst = 1+(F t x).fst ∧
      (soundRest+Z [] t' x).snd = (F t x).snd
    have hF : F t x = Z [] t' x := by
      change Z [] (projIcc 0 T hT t) x = _
      rw [ht']
    rw [hF]
    exact ⟨rfl,zero_add _⟩
  let R (i : Fin 3) : AcousticFibre :=
    (-(v t x i)) • W i + c t x • energyPairMap ((W i).snd i,(W i).fst • axis i)
  have hRHS : D t' x = ∑ i : Fin 3, R i := by
    rw [hD t' x,soundPhysicalRHS_nil]
    apply Finset.sum_congr rfl
    intro i _
    rw [soundPrincipal_apply,hS.1,hS.2,acousticPrincipal_apply,inner_axis]
    change -(v t x i) • W i +
      c t x • energyPairMap (⟪axis i,(W i).snd⟫,(W i).fst • axis i) = R i
    have hInner : ⟪axis i,(W i).snd⟫ = (W i).snd i :=
      (real_inner_comm ((W i).snd) (axis i)).trans (inner_axis _ _)
    rw [hInner]
  have hP : (D t' x).fst = -fderiv ℝ (c t) x (v t x)+c t x*divergence (v t) x := by
    have hTerm (i : Fin 3) : P (R i) = -(v t x i * (W i).fst) + c t x * (W i).snd i := by
      dsimp only [R]
      rw [map_add, map_smul, map_smul]
      change -(v t x i) * (W i).fst + c t x * (W i).snd i = _
      rw [neg_mul]
    have he : P (D t' x) = -fderiv ℝ (c t) x (v t x)+c t x*divergence (v t) x := by
      rw [hRHS,map_sum,hCv,hDiv]
      simp only [hTerm,Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.mul_sum]
    simpa only [P,WithLp.fstL_apply] using he
  have hQ : (D t' x).snd = -fderiv ℝ (v t) x (v t x)+c t x • gradient (c t) x := by
    have hTerm (i : Fin 3) : Q (R i) = -(v t x i • (W i).snd) + c t x • ((W i).fst • axis i) := by
      dsimp only [R]
      rw [map_add, map_smul, map_smul]
      change -(v t x i) • (W i).snd + c t x • ((W i).fst • axis i) = _
      rw [neg_smul]
    have he : Q (D t' x) = -fderiv ℝ (v t) x (v t x)+c t x • gradient (c t) x := by
      rw [hRHS,map_sum,hVv,← hGrad]
      simp only [hTerm,Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.smul_sum]
    simpa only [Q,WithLp.sndL_apply] using he
  change (derivWithin (fun s => c s x) (Ici 0) t+fderiv ℝ (c t) x (v t x) =
    c t x*divergence (v t) x) ∧ (derivWithin (fun s => v s x) (Ici 0) t+
    fderiv ℝ (v t) x (v t x) = c t x • gradient (c t) x)
  rw [htc,htv,hP,hQ]
  constructor <;> abel

end ChaplyginBlowup.Acoustic
