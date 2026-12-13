import ChaplyginBlowup.SeedFixedHistoryBaseTimeGrades
import ChaplyginBlowup.SeedGevreySpatialLinear

/-! Physical background with its constant rest state removed. The spatial
energy controls the value, while every positive finite time order uses
the prepared time estimates on the same solution. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

theorem PreparedFiniteSeedHistory.background_perturbation_time_slices (b : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ H D : ℝ, 0 < H ∧ 0 < D ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    ∀ (t : Icc (0:ℝ) T) i, i ≤ b →
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime))
        (fun z => W z-((0,1):SoundState)) (t,x)) (H*μ^(if i=0 then 1 else 2 : ℕ)) D := by
  obtain ⟨C,Rc,hC,hRc,positive⟩ := PreparedFiniteSeedHistory.base_positiveTimeGrades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let L := soundFibreEquiv.symm.toContinuousLinearMap
  let H := (1+‖L‖)*max M C
  let D := max r⁻¹ Rc
  have hmax : 0 < max M C := hM.trans_le (le_max_left _ _)
  have scale : ‖L‖*max M C ≤ H :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hmax.le
  refine ⟨H,D,mul_pos (by positivity) hmax,hRc.trans_le (le_max_right _ _),?_⟩
  intro X τ μ hτ hμ unit N w φ m a P₂ V K hist T S W t i hi
  have rates := positive hτ hμ unit hist
  obtain ⟨_,_,⟨Z,Y,_,read,sx,rep,_,_,_,bounds⟩,_,_,_,sw,_⟩ := hist
  have ht : 0 < T := div_pos hτ hμ
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  let F := soundFibreEquiv ∘ W
  let G (z : SpaceTime) := F z-soundRest
  have sg : ContDiffOn ℝ ∞ G S := (soundFibreEquiv.contDiff.comp_contDiffOn sw).sub contDiffOn_const
  let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
  have repr : (fun z => W z-((0,1):SoundState))=L ∘ G := by
    funext z
    change W z-((0,1):SoundState)=soundFibreEquiv.symm (soundFibreEquiv (W z)-soundRest)
    rw [map_sub,ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have pull : (fun x : Space => orderedDerivativeWithin S (d i) (L ∘ G) (t,x)) =
      L ∘ fun x : Space => orderedDerivativeWithin S (d i) G (t,x) :=
    funext fun x => orderedDerivativeWithin_map hs sg L _ (show (t.val,x) ∈ S from ⟨t.property,mem_univ _⟩)
  have smooth : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S (d i) G (t,x)) :=
    contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs sg _).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have inner : SpatialGevreyL2 (fun x : Space => orderedDerivativeWithin S (d i) G (t,x))
      (max M C*μ^(if i=0 then 1 else 2 : ℕ)) D := by
    cases i with
    | zero =>
      have base : SpatialGevreyL2 (Z [] t : Space → AcousticFibre) (M*μ) r⁻¹ := by
        refine spatialGevreyL2_of_physicalWords 5 hr _ (fun l => Y l t) ?_ (fun j => (bounds t j).1)
        intro l
        exact (rep l t).trans (Filter.Eventually.of_forall fun y => congrFun
          (soundSpatialJets_eq_orderedDerivative _ (fun j x => sx j t x) l) y)
      have eq : (fun x : Space => G (t,x))=(Z [] t : Space → AcousticFibre) := by
        funext x
        change soundFibreEquiv (w.v t x,(w.ρ t x)⁻¹)-soundRest=_
        rw [read t x]
        abel
      simp only [d,List.replicate_zero,orderedDerivativeWithin,if_true,pow_one]
      rw [eq]
      exact spatialGevreyL2_mono (mul_nonneg hM.le hμ.le) (inv_nonneg.mpr hr.le)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le) (le_max_left _ _) base
    | succ k =>
      have same (j : ℕ) : orderedDerivativeWithin S (d (j+1)) G =
          orderedDerivativeWithin S (d (j+1)) F := by
        induction j with
        | zero =>
          funext z
          exact congrArg (fun A : SpaceTime →L[ℝ] AcousticFibre => A (1,0))
            (fderivWithin_sub_const (𝕜 := ℝ) (f := F) (s := S) (x := z) soundRest)
        | succ j ih => exact congrArg (fun A : SpaceTime → AcousticFibre =>
            fun z => fderivWithin ℝ A S z (1,0)) ih
      rw [same k]
      simp only [Nat.succ_ne_zero,if_false]
      change SpatialGevreyL2 (fun x => soundSlabTimeJet S F (k+1) (t,x))
        (max M C*μ^2) (max r⁻¹ Rc)
      exact spatialGevreyL2_mono (mul_nonneg hC.le (sq_nonneg μ)) hRc.le
        (mul_le_mul_of_nonneg_right (le_max_right M C) (sq_nonneg μ)) (le_max_right r⁻¹ Rc)
        (rates (k+1) (Nat.succ_pos k) (by omega) t)
  change SpatialGevreyL2 (fun x : Space => orderedDerivativeWithin S (d i)
    (fun z => W z-((0,1):SoundState)) (t,x)) _ _
  rw [repr,pull]
  have power := pow_nonneg hμ.le (if i=0 then 1 else 2 : ℕ)
  exact spatialGevreyL2_mono (mul_nonneg (norm_nonneg L) (mul_nonneg hmax.le power))
    (hRc.le.trans (le_max_right _ _))
    ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right scale power))
    le_rfl (inner.postcomp smooth L)

end ChaplyginBlowup.Seed
