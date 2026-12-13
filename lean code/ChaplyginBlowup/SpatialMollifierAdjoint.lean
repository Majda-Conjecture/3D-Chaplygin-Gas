import ChaplyginBlowup.SpatialAverageWeakDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Moving the actual smoothing operators between the two sides of an L² pairing. -/

noncomputable section

open ContinuousLinearMap
open scoped Distributions RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

theorem spatialMollifier_inner (n : ℕ) (u v : L²) :
    ⟪u,spatialMollifier n v⟫ = ⟪spatialMollifier n u,v⟫ :=
  (spatialTranslationAverage_inner _ _ _ (spatialSmoothingKernel_even n) u v).symm

theorem spatialMollifierDerivative_commute (n : ℕ) (e : Space) (P : L² →L[ℝ] L²)
    (hP : ∀ d u, P (translateSpatialL2 d u) = translateSpatialL2 d (P u)) (u : L²) :
    P (spatialMollifierDerivative n e u) = spatialMollifierDerivative n e (P u) := by
  let k : SpatialTest ℝ := -TestFunction.lineDerivCLM (k := ⊤) ℝ e (spatialSmoothingTest n)
  exact spatialTranslationAverage_commute k k.contDiff.continuous k.hasCompactSupport P hP u

set_option maxHeartbeats 1600000 in
theorem spatialMollifierDerivative_inner (n : ℕ) (e : Space) (u v : L²) :
    ⟪spatialMollifierDerivative n e u,v⟫ = -⟪u,spatialMollifierDerivative n e v⟫ := by
  let J := spatialMollifier (K := K) n
  let D := spatialMollifierDerivative (K := K) n e
  have hL : HasDerivAt (fun s : ℝ => ⟪translateSpatialL2 (s • e) (J u),v⟫) ⟪D u,v⟫ 0 := by
    have hh := (spatialMollifier_hasWeakDerivative n e u).hasDerivAt_translate 0
    simpa only [J,D,inner_zero_right,zero_add,zero_smul,translateSpatialL2_zero] using
      hh.inner ℝ (hasDerivAt_const 0 v)
  have hR : HasDerivAt (fun s : ℝ => ⟪u,translateSpatialL2 ((-s) • e) (J v)⟫) (-⟪u,D v⟫) 0 := by
    have hh := (spatialMollifier_hasWeakDerivative n e v).hasDerivAt_translate (-(0 : ℝ))
    have h := hh.scomp 0 ((hasDerivAt_id (0:ℝ)).neg)
    have h' : HasDerivAt (fun s : ℝ => translateSpatialL2 ((-s) • e) (J v)) (-(D v)) 0 := by
      simpa only [J,D,Function.comp_def,id_eq,neg_zero,zero_smul,translateSpatialL2_zero,
        neg_smul,one_smul] using h
    simpa only [inner_neg_right,inner_zero_left,add_zero] using (hasDerivAt_const 0 u).inner ℝ h'
  have hEq : (fun s : ℝ => ⟪translateSpatialL2 (s • e) (J u),v⟫) =
      fun s : ℝ => ⟪u,translateSpatialL2 ((-s) • e) (J v)⟫ := by
    funext s
    let d := s • e
    have hInv : translateSpatialL2 d (translateSpatialL2 (-d) v) = v := by
      rw [translateSpatialL2_add,add_neg_cancel,translateSpatialL2_zero]
    change ⟪translateSpatialL2 d (J u),v⟫ = ⟪u,translateSpatialL2 ((-s) • e) (J v)⟫
    calc
      _ = ⟪translateSpatialL2 d (J u),translateSpatialL2 d (translateSpatialL2 (-d) v)⟫ :=
        congrArg (fun w => ⟪translateSpatialL2 d (J u),w⟫) hInv.symm
      _ = ⟪J u,translateSpatialL2 (-d) v⟫ :=
        (translateSpatialL2 d).inner_map_map (J u) (translateSpatialL2 (-d) v)
      _ = ⟪u,J (translateSpatialL2 (-d) v)⟫ := (spatialMollifier_inner n ..).symm
      _ = _ := by
        have h := spatialTranslationAverage_translate (spatialSmoothingKernel n)
          (spatialSmoothingKernel_smooth n).continuous (spatialSmoothingKernel_compact n) (-d) v
        change translateSpatialL2 (-d) (J v) = J (translateSpatialL2 (-d) v) at h
        rw [← h,show -d = (-s) • e by simp [d,neg_smul]]
  rw [hEq] at hL
  exact hL.unique hR

end ChaplyginBlowup
