import ChaplyginBlowup.SoundProfileAngleFirstClosedWord
import ChaplyginBlowup.SoundProfileAcousticSubwordReadout
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Group the spatial and angular entries of a derivative word on a
single time slice. The order in time remains the one-sided slab order. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray

theorem orderedDerivative_eq_of_perm {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : ContDiff ℝ ∞ f) {l u : List X} (h : l.Perm u) :
    orderedDerivative l f = orderedDerivative u f := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [orderedDerivative,orderedDerivative,ih]
  | swap a b l =>
    let F := orderedDerivative l f
    have hF : ContDiff ℝ ∞ F := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hf.contDiffOn)
    have hd (x d : X) : fderiv ℝ (directional d F) x =
        (ContinuousLinearMap.apply ℝ E d).comp (fderiv ℝ (fderiv ℝ F) x) := by
      have hD : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
      exact ((ContinuousLinearMap.apply ℝ E d).hasFDerivAt.comp x ((hD.differentiable (by simp)) x).hasFDerivAt).fderiv
    funext x
    change (fderiv ℝ (directional a F) x) b = (fderiv ℝ (directional b F) x) a
    rw [hd,hd]
    have hTwo : (2 : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
    exact (hF.contDiffAt.isSymmSndFDerivAt (by simpa [minSmoothness] using hTwo)).eq b a
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem angularIndexWord_perm_spatial_append (l : List (Fin 4)) :
    ∃ (u : List (Fin 3)) (j : ℕ), l.Perm (u.map Fin.castSucc ++ List.replicate j (Fin.last 3)) := by
  induction l with
  | nil => exact ⟨[],0,List.Perm.nil⟩
  | cons a l ih =>
    obtain ⟨u,j,h⟩ := ih
    refine Fin.lastCases ?_ (fun i => ?_) a
    · refine ⟨u,j+1,(h.cons (Fin.last 3)).trans ?_⟩
      rw [List.replicate_succ]
      exact List.perm_middle.symm
    · refine ⟨i::u,j,?_⟩
      simpa only [List.map_cons,List.cons_append] using h.cons i.castSucc

theorem profileSlabTimeWordJet_entry_eq_closedProfileAngleWord {T : ℝ} (hT : 0 < T)
    (F : SoundProfile) (t : Icc (0:ℝ) T) (k m : ℕ) (q : ℝ) (w : Fin m → Fin 4)
    (hF : ContDiffOn ℝ ∞ F ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ))) :
    ∃ (h j : ℕ) (l : Fin h → Fin 3), h+j = m ∧ ∀ y : Space × ℝ,
      profileSlabTimeWordJet transverseLabelAngleAxis q (profileSoundFibre F) k t m y w =
        q • soundFibreEquiv (closedProfileAngleWord t
          (((List.ofFn (axis ∘ l)).map fun d => (0,d))++List.replicate k ((1,0):SpaceTime)) j F y) := by
  obtain ⟨u,j,hPerm⟩ := angularIndexWord_perm_spatial_append (List.ofFn w)
  refine ⟨u.length,j,u.get,?_,?_⟩
  · simpa only [List.length_ofFn,List.length_append,List.length_map,List.length_replicate] using hPerm.length_eq.symm
  · intro y
    let dirs := (List.ofFn (axis ∘ u.get))
    let α := transverseLabelAngleAxis
    let G := soundFibreEquiv.toContinuousLinearMap ∘ F
    let f := profileSlabTimeSlice T (profileSoundFibre F) k t
    have hG : ContDiffOn ℝ ∞ G ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) :=
      soundFibreEquiv.contDiff.comp_contDiffOn hF
    have hf : ContDiff ℝ ∞ f := profileSlabTimeSlice_contDiff hT (profileSoundFibre_contDiffOn hF) k t
    have hDir : dirs = u.map axis := by
      change List.ofFn (axis ∘ u.get) = _
      rw [← List.map_ofFn,List.ofFn_get]
    have hSorted : ((u.map Fin.castSucc ++ List.replicate j (Fin.last 3)).map α) =
        (dirs.map fun d => (d,0))++List.replicate j ((0,1):Space × ℝ) := by
      simp only [List.map_append,List.map_map,List.map_replicate,hDir,α,transverseLabelAngleAxis,
        Function.comp_def,Fin.lastCases_last,Fin.lastCases_castSucc]
    have hPerm' : (List.ofFn (α ∘ w)).Perm ((dirs.map fun d => (d,0))++List.replicate j ((0,1):Space × ℝ)) := by
      rw [← List.map_ofFn,← hSorted]
      exact hPerm.map α
    have he := closedProfile_angleFirst_eq_timeSliceWord hT G dirs k j t y.1 y.2 hG
    have hMap := congrFun (closedProfileAngleWord_map hT soundFibreEquiv.toContinuousLinearMap hF t
      ((dirs.map fun d => (0,d))++List.replicate k ((1,0):SpaceTime)) j) y
    change q • orderedDerivative (List.ofFn (α ∘ w)) f y = _
    rw [orderedDerivative_eq_of_perm hf hPerm']
    change q • orderedDerivative ((dirs.map fun d => (d,0))++List.replicate j ((0,1):Space × ℝ))
      (profileSlabTimeSlice T (fun z : ℝ × (Space × ℝ) => G ((z.1,z.2.1),z.2.2)) k t) y = _
    exact congrArg (q • ·) (he.symm.trans hMap)

end ChaplyginBlowup.Acoustic
