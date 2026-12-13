import ChaplyginBlowup.SeedBaseGevreyEnergy
import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.SmoothSpatialL2Jets
import ChaplyginBlowup.SpatialWeakTranslationOperator
import ChaplyginBlowup.WeakFourierDerivatives
import Mathlib.Logic.Equiv.Fin.Basic

/-! Identify the physical seed energy with the manuscript's Fourier
Sobolev norm, using the same actual derivatives at every order. -/

noncomputable section

open Finset MeasureTheory Set
open scoped ContDiff

namespace ChaplyginBlowup.Seed

private def axisWord {n : ℕ} (w : Fin n → Fin 3) : List Space :=
  (List.ofFn w).map axis

private theorem orderedDerivative_append_eq (l r : List Space) (f : Space → ℝ) :
    orderedDerivative (l ++ r) f = orderedDerivative l (orderedDerivative r f) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      simp only [List.cons_append,orderedDerivative,ih]

private theorem seedBaseCoordinate_contDiff (X : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x => seedBaseField X x i) :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp (seedBaseField_contDiff X)

private theorem seedBaseCoordinate_memLp (X : ℝ) (hX : 2 ≤ X)
    (i : Fin 3) (l : List (Fin 3)) :
    MemLp (orderedDerivative (l.map axis) (fun x => seedBaseField X x i)) 2
      (volume : Measure Space) := by
  obtain ⟨_,_,_,_,h⟩ := exists_seedBaseField_spatialDerivativeL2_uniform
  have he : (fun x => (iteratedFDeriv ℝ l.length (fun y => seedBaseField X y i) x)
        (fun j => axis (l.get j))) =
      orderedDerivative (l.map axis) (fun x => seedBaseField X x i) := by
    funext x
    rw [iteratedFDeriv_apply_coordinateWord _ _ (seedBaseCoordinate_contDiff X i),
      List.ofFn_get]
  exact he ▸ (h X hX i l.length l.get).1

set_option maxHeartbeats 5000000 in
private theorem exists_seedCoordinate_fourier (X : ℝ) (hX : 2 ≤ X)
    (i : Fin 3) (l : List (Fin 3)) (b : ℕ) :
    let f := orderedDerivative (l.map axis) (fun x => seedBaseField X x i)
    ∃ J G : Sobolev.SpatialL2,
      (J : Space → ℂ) =ᵐ[volume] (fun x => (f x : ℂ)) ∧
      Sobolev.IsWeightedTransform b J G ∧
      ‖G‖^2 = ∑ k ∈ range (b+1), (b.choose k:ℝ)*
        ∑ w : Fin k → Fin 3, lpNorm (orderedDerivative (axisWord w) f) 2
          (volume : Measure Space)^2 := by
  intro f
  have hSmooth : ContDiff ℝ ∞ f := contDiffOn_univ.mp
    (orderedDerivative_contDiffOn isOpen_univ _ (seedBaseCoordinate_contDiff X i).contDiffOn)
  obtain ⟨U,hU,hWeak⟩ := exists_smoothSpatialL2Jets hSmooth b (fun v _ => by
    change MemLp (orderedDerivative (v.map axis) (orderedDerivative (l.map axis) _)) 2 volume
    rw [← orderedDerivative_append_eq,← List.map_append]
    exact seedBaseCoordinate_memLp X hX i (v++l))
  let A := Complex.ofRealCLM.compLpL 2 (volume : Measure Space)
  let V (v : List Space) := A (U v)
  have hV : HasSpatialWeakDerivativesTo b V :=
    fun v e hv => IsSpatialWeakDerivative.compLpL (hWeak v hv e) Complex.ofRealCLM
  obtain ⟨G,hG,hEnergy⟩ := Sobolev.exists_weightedTransform_of_weakCoordinateJets b V hV
  have hRep (v : List Space) (hv : v.length ≤ b) :
      (V v : Space → ℂ) =ᵐ[volume] (fun x => Complex.ofReal (orderedDerivative v f x)) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure Space))
      (U v),hU v hv] with x hA hx
    exact hA.trans (congrArg Complex.ofReal hx)
  have hNorm (v : List Space) (hv : v.length ≤ b) :
      ‖V v‖ = lpNorm (orderedDerivative v f) 2 (volume : Measure Space) := by
    have hm := (Lp.memLp (U v)).ae_eq (hU v hv)
    rw [Lp.norm_def,← toReal_eLpNorm hm.1]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae
    filter_upwards [hRep v hv] with x hx
    rw [hx,Complex.norm_real]
  refine ⟨V [],G,hRep [] (Nat.zero_le b),hG,?_⟩
  rw [hEnergy]
  apply sum_congr rfl
  intro k hk
  congr 1
  apply sum_congr rfl
  intro w _
  rw [← show axisWord w = List.ofFn (fun j => axis (w j)) by rw [axisWord,List.map_ofFn]; rfl,
    hNorm _ (by simpa only [axisWord,List.length_map,List.length_ofFn] using
      Nat.lt_succ_iff.mp (mem_range.mp hk))]

set_option maxHeartbeats 6000000 in
theorem exists_seedBaseArraySobolevSize_fourier (X : ℝ) (hX : 2 ≤ X) (b m : ℕ) :
    ∃ J G : (Fin m → Fin 3) → Fin 3 → Sobolev.SpatialL2,
      (∀ w i, (J w i : Space → ℂ) =ᵐ[volume] (fun x =>
        ((iteratedFDeriv ℝ m (fun y => seedBaseField X y i) x)
          (fun j => axis (w j)) : ℂ)) ∧ Sobolev.IsWeightedTransform b (J w i) (G w i)) ∧
      seedBaseArraySobolevSize X b m = Real.sqrt (∑ w, ∑ i, ‖G w i‖^2) := by
  choose J G hJ hG hEnergy using fun (w : Fin m → Fin 3) (i : Fin 3) =>
    exists_seedCoordinate_fourier X hX i (List.ofFn w) b
  refine ⟨J,G,fun w i => ⟨?_,hG w i⟩,?_⟩
  · simpa only [iteratedFDeriv_apply_coordinateWord _ _ (seedBaseCoordinate_contDiff X i)] using hJ w i
  apply congrArg Real.sqrt
  let D (l : List Space) (i : Fin 3) :=
    (lpNorm (orderedDerivative l (fun x => seedBaseField X x i)) 2 (volume : Measure Space))^2
  let layer (n : ℕ) := ∑ w : Fin n → Fin 3, ∑ i, D (axisWord w) i
  have hLayer (k : ℕ) :
      (∑ w : Fin m → Fin 3, ∑ v : Fin k → Fin 3, ∑ i, D (axisWord v ++ axisWord w) i) =
        layer (m+k) := by
    rw [Nat.add_comm m k,sum_comm]
    let L (u : Fin (k+m) → Fin 3) := ∑ i, D (axisWord u) i
    calc
      _ = ∑ v : Fin k → Fin 3, ∑ w : Fin m → Fin 3, L (Fin.append v w) := by
        simp only [L,axisWord,List.ofFn_fin_append,List.map_append]
      _ = ∑ a : (Fin k → Fin 3) × (Fin m → Fin 3), L (Fin.appendEquiv k m a) := by
        exact (Fintype.sum_prod_type
          (fun a : (Fin k → Fin 3) × (Fin m → Fin 3) => L (Fin.append a.1 a.2))).symm
      _ = _ := (Fin.appendEquiv k m).sum_comp L
  have hReshape (w : Fin m → Fin 3) :
      (∑ i, ‖G w i‖^2) = ∑ k ∈ range (b+1), (b.choose k:ℝ)*
        ∑ v : Fin k → Fin 3, ∑ i, D (axisWord v ++ axisWord w) i := by
    simp_rw [hEnergy,← orderedDerivative_append_eq]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← mul_sum]
    congr 1
    exact sum_comm
  symm
  calc
    _ = ∑ k ∈ range (b+1), (b.choose k:ℝ)*
        ∑ w : Fin m → Fin 3, ∑ v : Fin k → Fin 3, ∑ i, D (axisWord v ++ axisWord w) i := by
      simp_rw [hReshape]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (mul_sum ..).symm
    _ = ∑ k ∈ range (b+1), (b.choose k:ℝ)*layer (m+k) :=
      sum_congr rfl fun k _ => congrArg ((b.choose k:ℝ) * ·) (hLayer k)
    _ = _ := by
      simp only [D,layer,axisWord,
        iteratedFDeriv_apply_coordinateWord _ _ (seedBaseCoordinate_contDiff X _)]

end ChaplyginBlowup.Seed
