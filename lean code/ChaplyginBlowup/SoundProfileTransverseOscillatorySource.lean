import ChaplyginBlowup.SoundProfilePhaseCoefficientMixedWeight
import ChaplyginBlowup.ClosedParameterIntegral

/-! Remove the angle-independent slow product before estimating the
actual transverse source. The surviving products retain an oscillatory
factor at their original lower indices and derivative order. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Angle

def profileOscillatoryIntegrand (T : ℝ) (n : ℕ) (b : SpaceTime → Space)
    (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (w : SpaceTime × ℝ) : SoundState :=
  let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+U i z
  ((∑ ij ∈ profileLevelPairs 1 (n-1) n,
    (closedProfileSpatialProduct T (U ij.1) (V ij.2) w+
      closedProfileSpatialProduct T (M ij.1 ∘ Prod.fst) (U ij.2) w))+
    ∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), closedProfileFastProduct T b (V ij.1) (U ij.2) w)+
    closedProfileVelocityModulation T b (V n) (U 1) w

set_option maxHeartbeats 7500000 in
theorem profile_centeredIntegrand_eq_oscillatory {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {n : ℕ} (hn : 1 ≤ n) (b : SpaceTime → Space)
    (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+U i z
    let G := meanProfileIntegrandWithin S n b V
    let F := profileOscillatoryIntegrand T n b M U
    let A (H : SoundProfile) (w : SpaceTime × ℝ) := H w-averageOf p (fun θ => H (w.1,θ))
    ContDiffOn ℝ ∞ b S →
    (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
    EqOn (A G) (A F) Ω := by
  intro S Ω V G F A hb hU
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hΩ : UniqueDiffOn ℝ Ω := hS.prod uniqueDiffOn_univ
  have hV (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (V i) Ω :=
    ((hU i hi).1.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).add (hU i hi).2
  have hG : ContDiffOn ℝ ∞ G Ω := meanProfileIntegrandWithin_contDiffOn hS hn hb hV
  have hAngle (i : ℕ) (hi : i ∈ Finset.Icc 1 n) {w : SpaceTime × ℝ} (hw : w ∈ Ω) :
      fderivWithin ℝ (V i) Ω w = (fderivWithin ℝ (M i) S w.1).comp (fst ℝ SpaceTime ℝ) +
        fderivWithin ℝ (U i) Ω w := by
    have hM := ((hU i hi).1.differentiableOn (by simp) w.1 hw.1).hasFDerivWithinAt
    have hD := ((hU i hi).2.differentiableOn (by simp) w hw).hasFDerivWithinAt
    exact ((hM.comp w (fst ℝ SpaceTime ℝ).hasFDerivAt.hasFDerivWithinAt (fun _ hz => hz.1)).add hD).fderivWithin (hΩ _ hw)
  have hFast (i : ℕ) (hi : i ∈ Finset.Icc 1 n) {w : SpaceTime × ℝ} (hw : w ∈ Ω) :
      closedProfileAngleDerivative T (V i) w = closedProfileAngleDerivative T (U i) w := by
    change fderivWithin ℝ (V i) Ω w (0,1) = fderivWithin ℝ (U i) Ω w (0,1)
    rw [hAngle i hi hw,add_apply,comp_apply,coe_fst',map_zero,zero_add]
  let C (z : SpaceTime) := ∑ ij ∈ profileLevelPairs 1 (n-1) n,
    soundSpaceOperator (M ij.1 z) (fderivWithin ℝ (M ij.2) S z)
  have hRight {lo k : ℕ} (hlo : 1 ≤ lo) {ij : ℕ × ℕ} (hij : ij ∈ profileLevelPairs lo (n-1) k) :
      ij.2 ∈ Finset.Icc 1 n := by
    obtain ⟨hil,hih⟩ := Finset.mem_Icc.mp (mem_product.mp (mem_filter.mp hij).1).2
    exact Finset.mem_Icc.mpr ⟨hlo.trans hil,hih.trans (Nat.sub_le _ _)⟩
  have hSlow (w : SpaceTime × ℝ) (hw : w ∈ Ω) : closedProfileKnownSlow T n V w = C w.1+
      ∑ ij ∈ profileLevelPairs 1 (n-1) n,
        (closedProfileSpatialProduct T (U ij.1) (V ij.2) w +
          closedProfileSpatialProduct T (M ij.1 ∘ Prod.fst) (U ij.2) w) := by
    dsimp only [closedProfileKnownSlow,C]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro ij hij
    let D (P : SoundProfile) := (fderivWithin ℝ P Ω w).comp (inl ℝ SpaceTime ℝ)
    have hid : (fst ℝ SpaceTime ℝ).comp (inl ℝ SpaceTime ℝ) = ContinuousLinearMap.id ℝ SpaceTime := rfl
    have hD : D (V ij.2) = fderivWithin ℝ (M ij.2) S w.1+D (U ij.2) := by
      dsimp only [D]
      rw [hAngle ij.2 (hRight le_rfl hij) hw,add_comp,comp_assoc,hid,comp_id]
    change soundSpaceOperator (V ij.1 w) (D (V ij.2)) =
      soundSpaceOperator (M ij.1 w.1) (fderivWithin ℝ (M ij.2) S w.1)+
        (soundSpaceOperator (U ij.1 w) (D (V ij.2))+soundSpaceOperator (M ij.1 w.1) (D (U ij.2)))
    change soundSpaceOperator (M ij.1 w.1+U ij.1 w) (D (V ij.2)) = _
    rw [map_add,LinearMap.add_apply]
    have hL : soundSpaceOperator (M ij.1 w.1) (D (V ij.2)) =
        soundSpaceOperator (M ij.1 w.1) (fderivWithin ℝ (M ij.2) S w.1)+
          soundSpaceOperator (M ij.1 w.1) (D (U ij.2)) := by rw [hD,map_add]
    rw [hL]
    abel
  have hRaw (w : SpaceTime × ℝ) (hw : w ∈ Ω) : G w = C w.1 + F w := by
    have hSum : (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), closedProfileFastProduct T b (V ij.1) (V ij.2) w) =
        ∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), closedProfileFastProduct T b (V ij.1) (U ij.2) w := by
      apply sum_congr rfl
      intro ij hij
      unfold closedProfileFastProduct
      rw [hFast ij.2 (hRight (by decide : 1 ≤ 2) hij) hw]
    have hMod : closedProfileVelocityModulation T b (V n) (V 1) w =
        closedProfileVelocityModulation T b (V n) (U 1) w := by
      unfold closedProfileVelocityModulation
      rw [hFast 1 (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩) hw]
    rw [show G = meanProfileIntegrandWithin S n b V from rfl,meanProfileIntegrandWithin_eq_closedPhaseProducts,
      hSlow w hw,hSum,hMod]
    dsimp only [F,profileOscillatoryIntegrand,V]
    abel
  intro w hw
  have hGcont : Continuous (fun θ : ℝ => G (w.1,θ)) := continuousOn_univ.mp
    (hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ _ => ⟨hw.1,mem_univ θ⟩))
  have hFcont : Continuous (fun θ : ℝ => F (w.1,θ)) :=
    (hGcont.sub (continuous_const (y := C w.1))).congr (fun θ => by
      change G (w.1,θ) - C w.1 = F (w.1,θ)
      rw [hRaw (w.1,θ) ⟨hw.1,mem_univ θ⟩,add_sub_cancel_left])
  have hAvg : averageOf p (fun θ => G (w.1,θ)) = C w.1+averageOf p (fun θ => F (w.1,θ)) := by
    rw [show (fun θ => G (w.1,θ)) = (fun θ => C w.1+F (w.1,θ)) from
      funext fun θ => hRaw (w.1,θ) ⟨hw.1,mem_univ θ⟩]
    unfold averageOf
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hFcont.intervalIntegrable _ _),
      intervalIntegral.integral_const,sub_zero,smul_add,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
  change G w-averageOf p (fun θ => G (w.1,θ)) = F w-averageOf p (fun θ => F (w.1,θ))
  rw [hRaw w hw,hAvg,add_sub_add_left_eq_sub]

end ChaplyginBlowup.Acoustic
