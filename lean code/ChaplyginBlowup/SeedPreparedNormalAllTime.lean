import ChaplyginBlowup.SeedPhaseNormalAllTime
import ChaplyginBlowup.SeedFixedHistoryBaseTimeGrades
import ChaplyginBlowup.SeedGevreySpatialLinear

/-! The normal in the selected history, with no assumed time estimates
on its higher derivatives. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

theorem PreparedFiniteSeedHistory.normal_time_grades (n : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C S₀ : ℝ, 0 < C ∧ 0 < S₀ ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
      ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
        {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
      let T := τ/μ
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      ∀ t : Icc (0:ℝ) T, ∀ j ≤ n, SpatialGevreySup
        (fun x => orderedDerivativeWithin S (List.replicate j ((1,0):SpaceTime)) m (t,x))
        (C*μ^(if j = 0 then 0 else 1)) S₀ := by
  obtain ⟨Ct,Rt,hCt,hRt,rate⟩ := PreparedFiniteSeedHistory.base_positiveTimeGrades n
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨E,hE,embed⟩ := exists_SpatialGevreySup_of_L2 (F := Space)
  let π := WithLp.sndL 2 ℝ ℝ Space
  let D := max r⁻¹ Rt
  let H := ‖π‖*max M Ct
  let G := E*(1+8*D+(4*D)^2*4)*H
  let Qv := max (4*D) R
  have hD : 0 < D := hRt.trans_le (le_max_right _ _)
  have hH : 0 ≤ H := mul_nonneg (norm_nonneg _) (hM.le.trans (le_max_left _ _))
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hQv : 0 < Qv := hR.trans_le (le_max_right _ _)
  obtain ⟨C,S₀,hC,hS₀,normal⟩ := exists_phaseNormal_time_grades n hG hB hQv
  refine ⟨C,S₀,hC,hS₀,?_⟩
  intro X τ μ hτ hμ hu N w φ m a P₂ V K data T S t
  have rates := rate hτ hμ hu data
  obtain ⟨_,_,⟨Z,Y,_,read,space,rep,_,_,_,bounds⟩,_,_,_,hW,hφ,hm,_,_,_,geo,_,_,_,_,_,_,_,_,_,gm,_⟩ := data
  let U (z : SpaceTime) := soundFibreEquiv (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
  let v (z : SpaceTime) := w.v z.1 z.2
  let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
  have hT : 0 < T := div_pos hτ hμ
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sm : ContDiffOn ℝ ∞ U S := soundFibreEquiv.contDiff.comp_contDiffOn hW
  have vv : v = π ∘ U := rfl
  apply normal hT hμ.le hu φ m v hφ hW.fst hm (fun z hz => ⟨(geo z hz).1,(geo z hz).2.2⟩) t
    (spatialGevreySup_mono hB hR.le le_rfl (le_max_right _ _) (gm t).1)
  intro j hj
  have g : SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d j) v (t,x)) (H*μ) D := by
    cases j with
    | zero =>
      have gg : SpatialGevreyL2 (Z [] t : Space → AcousticFibre) (M*μ) r⁻¹ := by
        refine spatialGevreyL2_of_physicalWords 5 hr _ (fun l => Y l t) ?_ (fun i => (bounds t i).1)
        intro l
        exact (rep l t).trans (Filter.Eventually.of_forall fun x => congrFun
          (soundSpatialJets_eq_orderedDerivative _ (fun a y => space a t y) l) x)
      have zz := soundSpatialJets_contDiff _ (fun j x => space j t x) []
      have gv := gg.postcomp zz π
      have eq : w.v t = π ∘ (Z [] t : Space → AcousticFibre) := by
        funext x
        have h := congrArg (fun e : AcousticFibre => e.snd) (read t x)
        change w.v t x = (0:Space)+(Z [] t x).snd at h
        rwa [zero_add] at h
      change SpatialGevreyL2 (w.v t) _ _
      rw [eq]
      apply spatialGevreyL2_mono (mul_nonneg (norm_nonneg _) (mul_nonneg hM.le hμ.le)) (inv_pos.mpr hr).le _ (le_max_left _ _) gv
      dsimp only [H]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)) hμ.le
    | succ j =>
      have gU := rates (j+1) (by omega) (by omega) t
      have smooth := soundSlabTimeJet_slice_smooth hT sm (j+1) t
      have gV := gU.postcomp smooth π
      have readV (x : Space) := orderedDerivativeWithin_map hs sm π (d (j+1)) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
      rw [vv]
      simp_rw [readV]
      have pow : μ^2 ≤ μ := by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hu hμ.le
      have cmp : ‖π‖*(Ct*μ^2) ≤ H*μ := by
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)) pow (sq_nonneg μ) hH
      exact spatialGevreyL2_mono (by positivity) hRt.le cmp (le_max_right _ _) gV
  have smooth : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S (d j) v (t,x)) :=
    contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs hW.fst (d j)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have cap : E*(1+8*D+(4*D)^2*4)*(H*μ) = G*μ := (mul_assoc ..).symm
  exact spatialGevreySup_mono (by positivity) (by positivity) cap.le (le_max_left _ _)
    (embed (mul_nonneg hH hμ.le) hD.le smooth g)

end ChaplyginBlowup.Seed
