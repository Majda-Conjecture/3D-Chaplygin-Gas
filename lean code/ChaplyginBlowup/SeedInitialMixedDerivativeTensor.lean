import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.SpatialJetSupremum
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Recover the full derivatives used by the initial phase-graph Sobolev
estimate from exactly the spatial coordinate and angular derivatives in
the profile bounds. Every coordinate expansion costs at most four choices. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Sobolev

private def spacePhaseAxis : Option (Fin 3) → Space × ℝ
  | none => (0,1)
  | some i => (axis i,0)

private def spacePhaseCoord (z : Space × ℝ) : Option (Fin 3) → ℝ
  | none => z.2
  | some i => z.1 i

private theorem spacePhase_sum_coordinates (z : Space × ℝ) :
    (∑ i, spacePhaseCoord z i • spacePhaseAxis i) = z := by
  have h : (∑ i : Fin 3, z.1 i • axis i) = z.1 := by
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z.1
  rw [Fintype.sum_option]
  apply Prod.ext <;> simp [spacePhaseAxis,spacePhaseCoord,h,Prod.fst_sum,Prod.snd_sum]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem angle_slice_derivatives {F : Space × ℝ → E} (hF : ContDiff ℝ ∞ F) (j : ℕ) :
    orderedDerivative (List.replicate j ((0,1):Space × ℝ)) F =
      fun z => iteratedDeriv j (fun θ => F (z.1,θ)) z.2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let G := orderedDerivative (List.replicate j ((0,1):Space × ℝ)) F
    have sm := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hF.contDiffOn :
      ContDiffOn ℝ ∞ G univ)
    funext z
    rw [List.replicate_succ,iteratedDeriv_succ]
    have h := ((sm.differentiable (by simp) z).hasFDerivAt.comp z.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).hasDerivAt.deriv
    have e : (fun θ => G (z.1,θ)) = iteratedDeriv j (fun θ => F (z.1,θ)) :=
      funext fun θ => congrFun ih (z.1,θ)
    rw [← e]
    exact h.symm

private theorem space_slice_derivatives {G : Space × ℝ → E} (hG : ContDiff ℝ ∞ G)
    (l : List (Fin 3)) (z : Space × ℝ) :
    orderedDerivative (l.map (fun i => (axis i,(0:ℝ)))) G z =
      coordinateJet (fun x => G (x,z.2)) l z.1 := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    let H := orderedDerivative (l.map (fun a => (axis a,(0:ℝ)))) G
    have sm := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hG.contDiffOn :
      ContDiffOn ℝ ∞ H univ)
    have h := ((sm.differentiable (by simp) z).hasFDerivAt.comp z.1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
    have e : (fun x => H (x,z.2)) = coordinateJet (fun x => G (x,z.2)) l :=
      funext fun x => ih (x,z.2)
    change fderiv ℝ H z (axis i,0) = fderiv ℝ (coordinateJet _ l) z.1 (axis i)
    rw [← e]
    exact (congrArg (fun A : Space →L[ℝ] E => A (axis i)) h).symm

private theorem sorted_spacePhase_word {F : Space × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (w : List (Option (Fin 3))) :
    ∃ (l : List (Fin 3)) (j : ℕ), l.length+j = w.length ∧
      orderedDerivative (w.map spacePhaseAxis) F =
        orderedDerivative (l.map (fun i => (axis i,(0:ℝ))))
          (orderedDerivative (List.replicate j ((0,1):Space × ℝ)) F) := by
  induction w with
  | nil => exact ⟨[],0,rfl,rfl⟩
  | cons e w ih =>
    obtain ⟨l,j,hlen,he⟩ := ih
    cases e with
    | some i =>
      refine ⟨i::l,j,by simp only [List.length_cons]; omega,?_⟩
      exact congrArg (directional (axis i,(0:ℝ))) he
    | none =>
      refine ⟨l,j+1,by simp only [List.length_cons]; omega,?_⟩
      rw [List.map_cons,orderedDerivative,he,List.replicate_succ]
      exact funext fun z => (orderedDerivative_directional isOpen_univ _ (0,1)
        (orderedDerivative_contDiffOn isOpen_univ _ hF.contDiffOn) (mem_univ z)).symm

private theorem spacePhaseTensor_coordinate_readout {F : Space × ℝ → E} (hF : ContDiff ℝ ∞ F)
    {n : ℕ} (w : Fin n → Option (Fin 3)) :
    ∃ (l : List (Fin 3)) (j : ℕ), l.length+j = n ∧
      (fun z => iteratedFDeriv ℝ n F z (fun i => spacePhaseAxis (w i))) =
        fun z : Space × ℝ => coordinateJet (fun x => iteratedDeriv j (fun θ => F (x,θ)) z.2) l z.1 := by
  obtain ⟨l,j,hlen,he⟩ := sorted_spacePhase_word hF (List.ofFn w)
  have hlen' : l.length+j = n := by simpa only [List.length_ofFn] using hlen
  let A := orderedDerivative (List.replicate j ((0,1):Space × ℝ)) F
  have sm := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hF.contDiffOn :
    ContDiffOn ℝ ∞ A univ)
  refine ⟨l,j,hlen',?_⟩
  funext z
  rw [iteratedFDeriv_apply_directionWord n _ hF z]
  have word : List.ofFn (fun i => spacePhaseAxis (w i)) = (List.ofFn w).map spacePhaseAxis := by
    simp only [List.map_ofFn,Function.comp_def]
  rw [word,he]
  exact (space_slice_derivatives sm l z).trans (by rw [angle_slice_derivatives hF])

theorem initial_fullJet_pointwise_of_mixed_coordinates {F : Space × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (n : ℕ) {B : ℝ} (jets : ∀ (l : List (Fin 3)) (j : ℕ), l.length+j = n →
      ∀ z : Space × ℝ, ‖coordinateJet (fun x => iteratedDeriv j (fun θ => F (x,θ)) z.2) l z.1‖ ≤ B)
    (z : Space × ℝ) : ‖iteratedFDeriv ℝ n F z‖ ≤ 4^n*B := by
  apply (tensor_norm_le_sum_coordinates spacePhaseAxis spacePhaseCoord spacePhase_sum_coordinates
    (fun v i => by cases i with
      | none => exact norm_snd_le v
      | some a => exact (PiLp.norm_apply_le v.1 a).trans (norm_fst_le v)) _).trans
  calc
    _ ≤ ∑ _w : Fin n → Option (Fin 3), B := Finset.sum_le_sum fun w _ => by
      obtain ⟨l,j,hlen,eq⟩ := spacePhaseTensor_coordinate_readout hF w
      exact (congrArg norm (congrFun eq z)).le.trans (jets l j hlen z)
    _ = _ := by simp [Fintype.card_pi]

theorem initial_fullJet_of_mixed_coordinates {F : Space × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (ν : Measure (Space × ℝ)) (n : ℕ) {B : ℝ}
    (jets : ∀ (l : List (Fin 3)) (j : ℕ), l.length+j = n →
      let G (z : Space × ℝ) := coordinateJet (fun x => iteratedDeriv j (fun θ => F (x,θ)) z.2) l z.1
      MemLp G 2 ν ∧ lpNorm G 2 ν ≤ B) :
    MemLp (iteratedFDeriv ℝ n F) 2 ν ∧ lpNorm (iteratedFDeriv ℝ n F) 2 ν ≤ 4^n*B := by
  let T := iteratedFDeriv ℝ n F
  let G (w : Fin n → Option (Fin 3)) (z : Space × ℝ) := T z (fun i => spacePhaseAxis (w i))
  have est (w : Fin n → Option (Fin 3)) : MemLp (G w) 2 ν ∧ lpNorm (G w) 2 ν ≤ B := by
    obtain ⟨l,j,hlen,eq⟩ := spacePhaseTensor_coordinate_readout hF w
    change MemLp (fun z => T z (fun a => spacePhaseAxis (w a))) 2 ν ∧
      lpNorm (fun z => T z (fun a => spacePhaseAxis (w a))) 2 ν ≤ B
    dsimp only [T]; rw [eq]; exact jets l j hlen
  let P (w : Fin n → Option (Fin 3)) (z : Space × ℝ) := ‖G w z‖
  have hP (w : Fin n → Option (Fin 3)) : MemLp (P w) 2 ν := (est w).1.norm
  have sumP : MemLp (∑ w, P w) 2 ν := memLp_finsetSum' _ (fun w _ => hP w)
  have pt (z : Space × ℝ) : ‖T z‖ ≤ (∑ w, P w) z := by
    simpa only [Finset.sum_apply,P,G] using tensor_norm_le_sum_coordinates spacePhaseAxis spacePhaseCoord
      spacePhase_sum_coordinates (fun v i => by cases i with
        | none => exact norm_snd_le v
        | some a => exact (PiLp.norm_apply_le v.1 a).trans (norm_fst_le v)) (T z)
  have meas := (hF.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).aestronglyMeasurable (μ := ν)
  refine ⟨sumP.mono meas (Eventually.of_forall fun z => (pt z).trans (le_abs_self _)),?_⟩
  apply (lpNorm_mono_real sumP pt).trans
  apply (lpNorm_sum_le (fun w _ => hP w) (by norm_num)).trans
  calc
    _ ≤ ∑ _w : Fin n → Option (Fin 3), B := Finset.sum_le_sum fun w _ =>
      (lpNorm_norm (est w).1.1 2).le.trans (est w).2
    _ = _ := by simp [Fintype.card_pi]

end ChaplyginBlowup.Seed
