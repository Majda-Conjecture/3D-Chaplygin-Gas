import ChaplyginBlowup.BesselWeakGain
import ChaplyginBlowup.SpatialWeakCoordinateWords
import ChaplyginBlowup.FiniteSpatialCoordinateJets
import ChaplyginBlowup.TimeL2OrderedSpatialProduct
import ChaplyginBlowup.BesselGainTimeSlices

/-! In the ordinary acoustic remainder the physical Bessel inverse can
supply two weak spatial derivatives. A time slice of each resulting jet
is the corresponding bounded Fourier operator on a lower input jet. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Sobolev

open TimeSobolev

def besselDirectionalL2 (e : Space) : SpatialL2 →L[ℝ] SpatialL2 :=
  ∑ i : Fin 3, e i • besselGradientL2 i

def besselSecondDirectionalL2 (e d : Space) : SpatialL2 →L[ℝ] SpatialL2 :=
  ∑ j : Fin 3, d j • (∑ i : Fin 3, e i • besselHessianL2 i j)

theorem besselL2_hasWeakDirectionalDerivative (u : SpatialL2) (e : Space) :
    IsSpatialWeakDerivative e (besselL2 u) (besselDirectionalL2 e u) := by
  simpa only [besselDirectionalL2,sum_apply,smul_apply] using
    spatialWeakDerivative_of_axis_family (fun i => besselGradientL2 i u)
      (fun i => besselL2_hasWeakDerivative u i) e

theorem besselDirectionalL2_hasWeakDerivative (u : SpatialL2) (e d : Space) :
    IsSpatialWeakDerivative e (besselDirectionalL2 d u) (besselSecondDirectionalL2 e d u) := by
  have h (j : Fin 3) := spatialWeakDerivative_of_axis_family (fun i => besselHessianL2 i j u)
    (fun i => besselGradientL2_hasWeakDerivative u i j) e
  intro φ
  simp only [besselDirectionalL2,besselSecondDirectionalL2,sum_apply,smul_apply,
    sum_inner,real_inner_smul_left,fun j => h j φ,mul_neg,Finset.sum_neg_distrib]

/-- The Fourier multiplier used after extracting the gained prefix of the derivative word. -/
def besselMapAtWord (m : ℕ) (l : List Space) : SpatialL2 →L[ℝ] SpatialL2 :=
  if l.length ≤ m then besselL2
  else if l.length = m+1 then besselDirectionalL2 (l.headD 0)
  else besselSecondDirectionalL2 (l.headD 0) (l.tail.headD 0)

/-- On coordinate words, the gained prefix contributes at most one
fixed operator from the finite family of Bessel multipliers. -/
theorem norm_besselMapAtCoordinateWord_le (m : ℕ) (l : List (Fin 3)) :
    ‖besselMapAtWord m (l.map axis)‖ ≤
      max 1 (max ‖besselL2‖ (∑ j : Fin 3, ‖besselGradientL2 j‖)) := by
  let C := max 1 (max ‖besselL2‖ (∑ j : Fin 3, ‖besselGradientL2 j‖))
  have hBase : ‖besselL2‖ ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hGrad (i : Fin 3) : ‖besselGradientL2 i‖ ≤ C := by
    exact (Finset.single_le_sum (fun j _ => norm_nonneg (besselGradientL2 j))
      (Finset.mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hOne (i : Fin 3) : besselDirectionalL2 (axis i) = besselGradientL2 i := by
    simp [besselDirectionalL2,axis,PiLp.single_apply,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']
  have hTwo (i j : Fin 3) : besselSecondDirectionalL2 (axis i) (axis j) = besselHessianL2 i j := by
    simp [besselSecondDirectionalL2,axis,PiLp.single_apply,ite_smul,Finset.sum_ite_eq,Finset.sum_ite_eq']
  change _ ≤ C
  by_cases hshort : l.length ≤ m
  · simpa only [besselMapAtWord,List.length_map,if_pos hshort] using hBase
  · by_cases hmiddle : l.length = m+1
    · cases l with
      | nil => simp at hmiddle
      | cons i l =>
        rw [besselMapAtWord,List.length_map,if_neg hshort,if_pos hmiddle]
        change ‖besselDirectionalL2 (axis i)‖ ≤ C
        rw [hOne]
        exact hGrad i
    · cases l with
      | nil => simp at hshort
      | cons i l =>
        cases l with
        | nil => simp only [List.length_cons,List.length_nil] at hshort hmiddle; omega
        | cons j l =>
          rw [besselMapAtWord,List.length_map,if_neg hshort,if_neg hmiddle]
          change ‖besselSecondDirectionalL2 (axis i) (axis j)‖ ≤ C
          rw [hTwo]
          exact (norm_besselHessianL2_le i j).trans (le_max_left _ _)

set_option maxHeartbeats 8800000 in
private theorem bessel_mappedWeakJets {D : Type*} (d : D → Space) (m : ℕ)
    (U : List D → SpatialL2)
    (hU : ∀ l, l.length < m → ∀ i, IsSpatialWeakDerivative (d i) (U l) (U (i::l))) :
    let V (l : List D) := besselMapAtWord m (l.map d) (U (l.drop (l.length-m)))
    (∀ l, l.length < m+2 → ∀ i, IsSpatialWeakDerivative (d i) (V l) (V (i::l))) ∧
    (∀ l, l.length ≤ m → V l = besselL2 (U l)) ∧
    (∀ l, l.length = m → ∀ i, V (i::l) = besselDirectionalL2 (d i) (U l)) ∧
    (∀ l, l.length = m → ∀ i j, V (i::j::l) = besselSecondDirectionalL2 (d i) (d j) (U l)) := by
  intro V
  have hSame {l : List D} (hl : l.length ≤ m) : V l = besselL2 (U l) := by
    simp only [V,besselMapAtWord,List.length_map,if_pos hl,Nat.sub_eq_zero_of_le hl,List.drop_zero]
  have h₁ {l : List D} (hl : l.length = m) (i : D) : V (i::l) = besselDirectionalL2 (d i) (U l) := by
    have hlen : (i::l).length = m+1 := by simp [hl]
    dsimp only [V,besselMapAtWord]
    rw [List.length_map,hlen,if_neg (by omega),if_pos rfl,show m+1-m = 1 by omega] <;> rfl
  have h₂ {l : List D} (hl : l.length = m) (i j : D) :
      V (i::j::l) = besselSecondDirectionalL2 (d i) (d j) (U l) := by
    have hlen : (i::j::l).length = m+2 := by simp [hl]
    dsimp only [V,besselMapAtWord]
    rw [List.length_map,hlen,if_neg (by omega),if_neg (by omega),show m+2-m = 2 by omega] <;> rfl
  refine ⟨?_,fun _ hl => hSame hl,fun _ hl => h₁ hl,fun _ hl => h₂ hl⟩
  intro l hl i
  by_cases hlt : l.length < m
  · rw [hSame hlt.le,hSame (by simpa only [List.length_cons] using Nat.succ_le_iff.mpr hlt)]
    exact besselL2_preserves_weakDerivative (hU l hlt i)
  by_cases heq : l.length = m
  · rw [hSame heq.le,h₁ heq i]
    exact besselL2_hasWeakDirectionalDerivative (U l) (d i)
  have hl' : l.length = m+1 := by omega
  cases l with
  | nil => simp at hl'
  | cons j l =>
    have hlen : l.length = m := by simp only [List.length_cons] at hl'; omega
    rw [h₁ hlen j,h₂ hlen i j]
    exact besselDirectionalL2_hasWeakDerivative (U l) (d i) (d j)

/-- The same two-order gain on a fixed spatial slice, with the retained
input word identified in the norm estimate. -/
theorem exists_besselL2_spatialWordJets (m : ℕ) (U : List Space → SpatialL2)
    (hU : HasSpatialWeakDerivativesTo m U) :
    let C := max 1 (max ‖besselL2‖ (∑ j : Fin 3, ‖besselGradientL2 j‖))
    ∃ V : List Space → SpatialL2, V [] = besselL2 (U []) ∧
      HasSpatialWeakDerivativesTo (m+2) V ∧
      ∀ l : List (Fin 3), l.length ≤ m+2 →
        ‖V (l.map axis)‖ ≤ C*‖U ((l.drop (l.length-m)).map axis)‖ := by
  intro C
  let V (l : List Space) := besselMapAtWord m l (U (l.drop (l.length-m)))
  have ⟨hV,_,_,_⟩ := bessel_mappedWeakJets (fun e : Space => e) m U
    (fun l hl e => hU l e hl)
  refine ⟨V,?_,?_,?_⟩
  · simp only [V,besselMapAtWord,List.length_nil,Nat.zero_le,if_pos,Nat.zero_sub,List.drop_zero]
  · intro l e hl
    simpa only [V,List.map_id_fun',id_eq] using hV l hl e
  · intro l _
    dsimp only [V]
    rw [List.length_map,← List.map_drop]
    exact (besselMapAtWord m (l.map axis)).le_of_opNorm_le (norm_besselMapAtCoordinateWord_le m l) _

/-- Apply the Fourier multiplier at the input order, then its first
and second directional derivatives on the two gained jet levels. -/
theorem exists_besselL2_traceJets {T : ℝ} (m : ℕ)
    (U : List Space → Trace T SpatialL2)
    (hU : ∀ t : Icc (0 : ℝ) T, HasSpatialWeakDerivativesTo m (fun l => U l t)) :
    ∃ V : List Space → Trace T SpatialL2,
      (∀ t : Icc (0 : ℝ) T, HasSpatialWeakDerivativesTo (m+2) (fun l => V l t)) ∧
      (∀ l, l.length ≤ m → ∀ t, V l t = besselL2 (U l t)) ∧
      (∀ l, l.length = m → ∀ e t, V (e::l) t = besselDirectionalL2 e (U l t)) ∧
      (∀ l, l.length = m → ∀ e d t, V (e::d::l) t = besselSecondDirectionalL2 e d (U l t)) ∧
      (∀ l, l.length ≤ m+2 → ∀ t,
        ‖V l t‖ ≤ ‖besselMapAtWord m l‖*‖U (l.drop (l.length-m)) t‖) := by
  let V (l : List Space) :=
    (besselMapAtWord m l).compLeftContinuous ℝ (Icc (0 : ℝ) T) (U (l.drop (l.length-m)))
  have hV (l : List Space) (t : Icc (0 : ℝ) T) :
      V l t = besselMapAtWord m l (U (l.drop (l.length-m)) t) := rfl
  have h (t : Icc (0 : ℝ) T) := bessel_mappedWeakJets id m (fun l => U l t)
    (fun l hl e => hU t l e hl)
  refine ⟨V,?_,?_,?_,?_,?_⟩
  · intro t l e hl
    simpa only [List.map_id,hV,id_eq] using (h t).1 l hl e
  · intro l hl t
    simpa only [List.map_id,hV] using (h t).2.1 l hl
  · intro l hl e t
    simpa only [List.map_id,hV,id_eq] using (h t).2.2.1 l hl e
  · intro l hl e d t
    simpa only [List.map_id,hV,id_eq] using (h t).2.2.2 l hl e d
  · intro l _ t
    rw [hV]
    exact (besselMapAtWord m l).le_opNorm _

set_option maxHeartbeats 10500000 in
theorem exists_besselL2_timeCoordinateJets {T : ℝ} (m : ℕ)
    (U : List (Fin 3) → TimeL2 T SpatialL2)
    (hU : ∀ᵐ t ∂timeMeasure T, ∀ l : List (Fin 3), l.length < m →
      ∀ i, IsSpatialWeakDerivative (axis i) (U l t) (U (i::l) t)) :
    ∃ V : List (Fin 3) → TimeL2 T SpatialL2,
      V [] = besselL2.compLpL 2 (timeMeasure T) (U []) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ l : List (Fin 3), l.length < m+2 →
        ∀ i, IsSpatialWeakDerivative (axis i) (V l t) (V (i::l) t)) ∧
      ∀ l, ‖V l‖ ≤ ‖besselMapAtWord m (l.map axis)‖*‖U (l.drop (l.length-m))‖ := by
  let τ := timeMeasure T
  let B (l : List (Fin 3)) := besselMapAtWord m (l.map axis)
  let k (l : List (Fin 3)) := l.drop (l.length-m)
  let V (l : List (Fin 3)) := (B l).compLpL 2 τ (U (k l))
  have hSlice : ∀ᵐ t ∂τ, ∀ l : List (Fin 3), V l t = B l (U (k l) t) :=
    ae_all_iff.mpr fun l => (B l).coeFn_compLpL (U (k l))
  refine ⟨V,by simp [V,k,B,besselMapAtWord,τ],?_,?_⟩
  · filter_upwards [hSlice,hU] with t hV hW
    intro l hl i
    rw [hV l,hV (i::l)]
    exact (bessel_mappedWeakJets axis m (fun j => U j t) hW).1 l hl i
  · intro l
    exact ((B l).compLpL 2 τ).le_of_opNorm_le ((B l).norm_compLpL_le (p := 2) (μ := τ)) _

set_option maxHeartbeats 8100000 in
theorem exists_besselL2_timeL2Jets {T : ℝ} (m : ℕ)
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo m U) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      V [] = besselL2.compLpL 2 (timeMeasure T) (U []) ∧
      HasTimeL2SpatialWeakDerivativesTo (m+2) V ∧
      ∀ l : List (Fin 3), ‖V (l.map axis)‖ ≤
        ‖besselMapAtWord m (l.map axis)‖*‖U ((l.drop (l.length-m)).map axis)‖ := by
  let J (l : List (Fin 3)) := U (l.map axis)
  obtain ⟨Q,hQ₀,hQ,hBound⟩ := exists_besselL2_timeCoordinateJets m J hU.coordinateSlices
  let V (l : List Space) := coordinateJetEvaluation l Q
  refine ⟨V,hQ₀,?_,?_⟩
  · intro l e hl
    exact coordinateJetEvaluation_timeL2_finiteWeakDerivative Q hQ l hl e
  · intro l
    simpa only [V,coordinateJetEvaluation_map_axis,J] using hBound l

theorem exists_timeJets_besselGradient_sub_bessel {T : ℝ} (m : ℕ) (i : Fin 3)
    (P Q : List Space → TimeL2 T SpatialL2)
    (hP : HasTimeL2SpatialWeakDerivativesTo m P) (hQ : HasTimeL2SpatialWeakDerivativesTo m Q) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = besselGradientL2 i (P [] t)-besselL2 (Q [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo (m+1) V := by
  obtain ⟨A,hA₀,hA,_⟩ := exists_besselGradient_timeL2Jets m i P hP
  obtain ⟨B,hB₀,hB,_⟩ := exists_besselL2_timeL2Jets m Q hQ
  refine ⟨A-B,?_,HasTimeL2SpatialWeakDerivativesTo.sub hA (hB.mono (by omega))⟩
  have hAv : ∀ᵐ t ∂timeMeasure T, A [] t = besselGradientL2 i (P [] t) := by
    rw [hA₀]
    exact (besselGradientL2 i).coeFn_compLpL _
  have hBv : ∀ᵐ t ∂timeMeasure T, B [] t = besselL2 (Q [] t) := by
    rw [hB₀]
    exact besselL2.coeFn_compLpL _
  filter_upwards [Lp.coeFn_sub (A []) (B []),hAv,hBv] with t h₁ h₂ h₃
  change (A []-B []) t = _
  rw [show (A []-B []) t = A [] t-B [] t from h₁,h₂,h₃]

end ChaplyginBlowup.Sobolev
