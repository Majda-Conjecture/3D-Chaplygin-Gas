import ChaplyginBlowup.AcousticFiniteLocalStrongSolution
import ChaplyginBlowup.SymmetricSlabWeakEnergy

/-! The finite acoustic response to a change in the actual forcing with the
same initial data. The zero word determines the entire derivative family. -/

noncomputable section

open Set Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem acousticCoordinateWord_ofList_ofFn {m : ℕ} (a : AcousticCoordinateWord m)
    (ha : (List.ofFn a.2).length ≤ m) : AcousticCoordinateWord.ofList (List.ofFn a.2) ha = a := by
  rcases a with ⟨⟨k,hk⟩,f⟩
  simp [AcousticCoordinateWord.ofList]
  exact (Fin.heq_fun_iff List.length_ofFn).mpr (List.get_ofFn f)

/-- All the listed words are successive spatial weak derivatives at every time. -/
abbrev AcousticCoordinateWord.HasTraceDerivatives {T : ℝ} {m : ℕ}
    (Y : AcousticCoordinateWord m → Trace T EnergySpace) : Prop :=
  ∀ (w : List (Fin 3)) (hw : w.length < m) (i : Fin 3) (t : Icc (0:ℝ) T),
    let a := AcousticCoordinateWord.ofList w hw.le
    let b := AcousticCoordinateWord.ofList (i::w) (Nat.succ_le_of_lt hw)
    IsSpatialWeakDerivative (axis i) (Y a t) (Y b t)

set_option maxHeartbeats 14000000 in
/-- The response bound applies to the difference of any two finite weak
evolutions with the same initial value, with exactly the source difference. -/
theorem AcousticFiniteLocalStrongResponse.trace_sub_norm_le {T : ℝ} {hT : 0 < T}
    {S : SymmetricSlabCoefficients T AcousticFibre}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {m : ℕ} {K : ℝ}
    (hResponse : AcousticFiniteLocalStrongResponse hT S c v m K)
    {x : EnergySpace} {F H : List Space → TimeL2 T EnergySpace}
    (hF : HasTimeL2SpatialWeakDerivativesTo m F) (hH : HasTimeL2SpatialWeakDerivativesTo m H)
    {Y Z : AcousticCoordinateWord m → Trace T EnergySpace}
    (hYw : AcousticCoordinateWord.HasTraceDerivatives Y)
    (hZw : AcousticCoordinateWord.HasTraceDerivatives Z)
    (hY : S.IsWeakEvolution ⊤ x (F []) (traceToLp hT.le (Y (AcousticCoordinateWord.ofList [] (Nat.zero_le m)))))
    (hZ : S.IsWeakEvolution ⊤ x (H []) (traceToLp hT.le (Z (AcousticCoordinateWord.ofList [] (Nat.zero_le m)))))
    (a : AcousticCoordinateWord m) (t : Icc (0:ℝ) T) :
    ‖Y a t-Z a t‖ ≤ Real.sqrt T*(∑ b : AcousticCoordinateWord m, ‖F b.directions-H b.directions‖)*
      Real.exp (K*T) := by
  let W := AcousticCoordinateWord m
  let z : W := AcousticCoordinateWord.ofList [] (Nat.zero_le m)
  let x₀ : List Space → EnergySpace := fun _ => 0
  have hx₀ : HasSpatialWeakDerivativesTo m x₀ := by
    intro l e hl φ
    simp [x₀]
  obtain ⟨Q,_,_,_,_,hQw,hQ,_,_,_,_,hBound,_⟩ :=
    hResponse x₀ hx₀ (fun l => F l-H l) (HasTimeL2SpatialWeakDerivativesTo.sub hF hH)
  have hDiff : S.IsWeakEvolution ⊤ 0 (F []-H []) (traceToLp hT.le (Y z-Z z)) := by
    simpa only [z,map_sub,sub_self] using hY.sub hZ
  have hRoot : Y z-Z z = Q z := hDiff.trace_eq_of_same_data hT
    (fun _ _ => by simp only [Submodule.starProjection_top,ContinuousLinearMap.id_apply])
    hQ
  have hWord (w : List (Fin 3)) (hw : w.length ≤ m) :
      let b := AcousticCoordinateWord.ofList w hw
      Y b t-Z b t = Q b t := by
    induction w with
    | nil =>
      exact congrArg (fun X : Trace T EnergySpace => X t) hRoot
    | cons i w ih =>
      have hw' : w.length < m := Nat.lt_of_succ_le hw
      have hStep := (hYw w hw' i t).sub (hZw w hw' i t)
      rw [ih hw'.le] at hStep
      exact hStep.unique (hQw w hw' i t)
  have ha : (List.ofFn a.2).length ≤ m := by
    rw [List.length_ofFn]
    exact Nat.lt_succ_iff.mp a.1.isLt
  have hEq : Y a t-Z a t = Q a t := by
    simpa only [acousticCoordinateWord_ofList_ofFn] using hWord (List.ofFn a.2) ha
  rw [hEq]
  simpa only [x₀,norm_zero,sum_const_zero,zero_add] using hBound a t

end ChaplyginBlowup.Acoustic
