import ChaplyginBlowup.WeightedSoundConservativeLowerPaths
import ChaplyginBlowup.OrderedSpatialFDerivTimePath

/-! The time rate of the actual conservative coefficients follows from
the background's time words and their true spatial gradients. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 15500000 in
theorem weightedSoundActualLower_ordered_hasDerivWithinAt
    {I : Set ℝ} {t : ℝ} (ht : t ∈ I) (x : Space)
    (g : Space → Space) (hg : ContDiff ℝ ∞ g)
    (c : ℝ → Space → ℝ) (v : ℝ → Space → Space) (c₁ : Space → ℝ) (v₁ : Space → Space)
    (hc : ∀ s ∈ I, ContDiff ℝ ∞ (c s)) (hv : ∀ s ∈ I, ContDiff ℝ ∞ (v s))
    (hc₁ : ContDiff ℝ ∞ c₁) (hv₁ : ContDiff ℝ ∞ v₁)
    (hCt : ∀ w : List Space, HasDerivWithinAt
      (fun s => orderedDerivative w (c s) x) (orderedDerivative w c₁ x) I t)
    (hVt : ∀ w : List Space, HasDerivWithinAt
      (fun s => orderedDerivative w (v s) x) (orderedDerivative w v₁ x) I t)
    (w : List Space) :
    let A (s : ℝ) (y : Space) := weightedSoundConservativeLower (g y) (energyPairMap (c s y,v s y))
      (fderiv ℝ (c s) y) (fderiv ℝ (v s) y)
    let A₁ (y : Space) := weightedSoundConservativeLower (g y) (energyPairMap (c₁ y,v₁ y))
      (fderiv ℝ c₁ y) (fderiv ℝ v₁ y)
    HasDerivWithinAt (fun s => orderedDerivative w (A s) x) (orderedDerivative w A₁ x) I t := by
  intro A A₁
  let Z (s : ℝ) (y : Space) := energyPairMap (c s y,v s y)
  let Z₁ (y : Space) := energyPairMap (c₁ y,v₁ y)
  let dC (s : ℝ) := fderiv ℝ (c s)
  let dV (s : ℝ) := fderiv ℝ (v s)
  let dC₁ := fderiv ℝ c₁
  let dV₁ := fderiv ℝ v₁
  have hZ (s : ℝ) (hs : s ∈ I) : ContDiff ℝ ∞ (Z s) :=
    energyPairMap.contDiff.comp ((hc s hs).prodMk (hv s hs))
  have hZ₁ : ContDiff ℝ ∞ Z₁ := energyPairMap.contDiff.comp (hc₁.prodMk hv₁)
  have hZt (j : List Space) :
      HasDerivWithinAt (fun s => orderedDerivative j (Z s) x) (orderedDerivative j Z₁ x) I t :=
    orderedDerivative_clm_apply_fixed_hasDerivWithinAt ht x (fun _ => energyPairMap)
      (fun s y => (c s y,v s y)) (fun y => (c₁ y,v₁ y)) contDiff_const
      (fun s hs => (hc s hs).prodMk (hv s hs)) (hc₁.prodMk hv₁)
      (fun l => orderedDerivative_prodMk_hasDerivWithinAt ht x c c₁ v v₁ hc hc₁ hv hv₁ l
        (hCt l) (hVt l)) j
  have hdc (s : ℝ) (hs : s ∈ I) : ContDiff ℝ ∞ (dC s) := (hc s hs).fderiv_right (by simp)
  have hdv (s : ℝ) (hs : s ∈ I) : ContDiff ℝ ∞ (dV s) := (hv s hs).fderiv_right (by simp)
  have hdc₁ : ContDiff ℝ ∞ dC₁ := hc₁.fderiv_right (by simp)
  have hdv₁ : ContDiff ℝ ∞ dV₁ := hv₁.fderiv_right (by simp)
  let B (s : ℝ) (y : Space) := (Z s y,(dC s y,dV s y))
  let B₁ (y : Space) := (Z₁ y,(dC₁ y,dV₁ y))
  have hB (s : ℝ) (hs : s ∈ I) : ContDiff ℝ ∞ (B s) := (hZ s hs).prodMk ((hdc s hs).prodMk (hdv s hs))
  have hB₁ : ContDiff ℝ ∞ B₁ := hZ₁.prodMk (hdc₁.prodMk hdv₁)
  have hBt (j : List Space) :
      HasDerivWithinAt (fun s => orderedDerivative j (B s) x) (orderedDerivative j B₁ x) I t := by
    exact orderedDerivative_prodMk_hasDerivWithinAt ht x Z Z₁
      (fun s y => (dC s y,dV s y)) (fun y => (dC₁ y,dV₁ y)) hZ hZ₁
      (fun s hs => (hdc s hs).prodMk (hdv s hs)) (hdc₁.prodMk hdv₁) j (hZt j)
      (orderedDerivative_prodMk_hasDerivWithinAt ht x dC dC₁ dV dV₁ hdc hdc₁ hdv hdv₁ j
        (orderedDerivative_fderiv_hasDerivWithinAt ht x c c₁ hc hc₁ hCt j)
        (orderedDerivative_fderiv_hasDerivWithinAt ht x v v₁ hv hv₁ hVt j))
  exact weightedSoundConservativeLower_ordered_hasDerivWithinAt ht x g hg B B₁ hB hB₁ hBt w

end ChaplyginBlowup.Acoustic
