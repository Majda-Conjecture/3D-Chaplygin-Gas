import ChaplyginBlowup.PiolaLabelNormBounds
import ChaplyginBlowup.PositiveCoefficientPowers
import ChaplyginBlowup.LagrangianCoefficientSmoothness

/-! The powers of the positive flow mass used in the Piola matrices. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 13500000 in
theorem exists_flowScaledMatrix_power_wordLp_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {P p : ℝ}, 2 ≤ P → |p| ≤ 3 →
    ∀ (F : Space → Space →L[ℝ] Space) (w : Space → ℝ),
    let A (x : Space) := spatialOperatorEntries (F x-1)
    ContDiff ℝ ∞ A → ContDiff ℝ ∞ w → (∀ x, w x ∈ Icc P⁻¹ P) →
    ∀ {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ {B₀ B₁ : ℝ}, 0 < B₀ → 0 < B₁ →
    (∀ I : List (Fin 3), I.length ≤ b →
      let a := orderedDerivative (I.map axis) A
      let d := orderedDerivative (I.map axis) (fun x => w x-1)
      MemLp a 2 (volume : Measure Space) ∧ MemLp d 2 (volume : Measure Space) ∧
        lpNorm a 2 volume ≤ B₀ ∧ lpNorm d 2 volume ≤ B₀) →
    (∀ I : List (Fin 3), I.length ≤ m →
      let a := orderedDerivative (I.map axis) A
      let d := orderedDerivative (I.map axis) (fun x => w x-1)
      MemLp a 2 (volume : Measure Space) ∧ MemLp d 2 (volume : Measure Space) ∧
        lpNorm a 2 volume ≤ B₁ ∧ lpNorm d 2 volume ≤ B₁) →
    let M (j : ℕ) := P^(4*(j+1))*Real.exp (8*((j:ℝ)+1)^3)*(3:ℝ)^j
    ∀ I : List (Fin 3), I.length ≤ m →
    let D := orderedDerivative (I.map axis) (fun x => spatialOperatorEntries ((w x)^p • F x-1))
    MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤
        (1+C*(M m+(2:ℝ)^m*max (M m) (M b)*B₀))*B₁ := by
  obtain ⟨K,hK,hProduct⟩ := exists_tame_smoothBilinear_wordLp_bound
    (K := ℝ) (L := SpatialMatrixEntries) (E := SpatialMatrixEntries)
  let B := (lsmul ℝ ℝ : ℝ →L[ℝ] SpatialMatrixEntries →L[ℝ] SpatialMatrixEntries)
  let I₀ := spatialOperatorEntries (1 : Space →L[ℝ] Space)
  let J := (ContinuousLinearMap.id ℝ ℝ).smulRight I₀
  let C := K*‖B‖+‖J‖+1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro P p hP hp F w A hA hw hRange b m hb hm B₀ B₁ hB₀ hB₁ hLo hHi M I hI D
  have hP₀ : 0 < P := zero_lt_two.trans_le hP
  let f (x : Space) := (w x)^p-1
  have hf : ContDiff ℝ ∞ f := (hw.rpow_const_of_ne (fun x =>
    ((inv_pos.mpr hP₀).trans_le (hRange x).1).ne')).sub contDiff_const
  have hM : ∀ j, 0 < M j := fun j => by dsimp only [M]; positivity
  have hF₀ : CoordinateL2Bound f b (M b*B₀) := by
    intro l hl
    have hh := Sobolev.lpNorm_positivePower_coordinates_of_wordBound hp hP hw hRange
      (m := b) (by omega) hB₀ (fun j hj => ⟨(hLo j hj).2.1,(hLo j hj).2.2.2⟩) l hl
    exact ⟨hh.1,hh.2.trans_eq (by dsimp only [M]; ring)⟩
  have hF₁ : CoordinateL2Bound f m (M m*B₁) := by
    intro l hl
    have hh := Sobolev.lpNorm_positivePower_coordinates_of_wordBound hp hP hw hRange
      (m := m) (by omega) hB₁ (fun j hj => ⟨(hHi j hj).2.1,(hHi j hj).2.2.2⟩) l hl
    exact ⟨hh.1,hh.2.trans_eq (by dsimp only [M]; ring)⟩
  have hA₁ : CoordinateL2Bound A m B₁ := fun l hl => ⟨(hHi l hl).1,(hHi l hl).2.2.1⟩
  let V (x : Space) := B (f x) (A x)
  have hV : ContDiff ℝ ∞ V := (B.contDiff.comp hf).clm_apply hA
  let R := max (M m) (M b)
  have hR : 0 ≤ R := (hM m).le.trans (le_max_left _ _)
  have hProd : CoordinateL2Bound V m ((2:ℝ)^m*(K*‖B‖*(R*(B₀*B₁)))) := by
    intro l hl
    have hh := hProduct f A hf hA B hb hm (mul_pos (hM b) hB₀) hB₀
      (fun j hj => ⟨(hF₁ j hj).1,(hA₁ j hj).1,(hF₁ j hj).2,(hA₁ j hj).2⟩)
      (fun j hj => ⟨(hF₀ j hj).2,(hLo j hj).2.2.1⟩) l hl
    have hMax : max (M m*B₁*B₀) (M b*B₀*B₁) = R*(B₀*B₁) := by
      rw [show M m*B₁*B₀ = M m*(B₀*B₁) by ring,
        show M b*B₀*B₁ = M b*(B₀*B₁) by ring,
        max_mul_of_nonneg _ _ (mul_nonneg hB₀.le hB₁.le)]
    refine ⟨hh.1,hh.2.trans ?_⟩
    rw [hMax]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity)
  have hExpr : (fun x => spatialOperatorEntries ((w x)^p • F x-1)) = A+(J ∘ f)+V := by
    funext x
    change spatialOperatorEntries ((w x)^p • F x-1) =
      spatialOperatorEntries (F x-1)+(f x) • I₀+(f x) • spatialOperatorEntries (F x-1)
    have hExpand : (w x)^p • F x-1 =
        (F x-1)+(f x • (1 : Space →L[ℝ] Space)+f x • (F x-1)) := by
      apply ContinuousLinearMap.ext
      intro y
      change (w x)^p • F x y-y = F x y-y+(f x • y+f x • (F x y-y))
      rw [← smul_add (f x) y (F x y-y),show y+(F x y-y) = F x y by abel]
      rw [show f x • F x y = (w x)^p • F x y-F x y by
        rw [show f x = (w x)^p-1 from rfl,sub_smul,one_smul]]
      abel
    simp only [hExpand,map_add,map_smul,I₀,add_assoc]
  have hSum := (hA₁.add hA (J.contDiff.comp hf) (hF₁.map J hf)).add
    (hA.add (J.contDiff.comp hf)) hV hProd
  dsimp only [D]
  rw [hExpr]
  refine ⟨(hSum I hI).1,(hSum I hI).2.trans ?_⟩
  have hK' : K*‖B‖ ≤ C := by dsimp only [C]; linarith only [norm_nonneg J]
  have hJ' : ‖J‖ ≤ C := by dsimp only [C]; linarith only [mul_nonneg hK.le (norm_nonneg B)]
  calc
    _ = (1+‖J‖*M m+(K*‖B‖)*((2:ℝ)^m*R*B₀))*B₁ := by ring
    _ ≤ (1+C*M m+C*((2:ℝ)^m*R*B₀))*B₁ :=
      mul_le_mul_of_nonneg_right (add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hJ' (hM m).le))
        (mul_le_mul_of_nonneg_right hK' (by positivity))) hB₁.le
    _ = _ := by dsimp only [R]; ring

set_option maxHeartbeats 11500000 in
theorem exists_massScaledFlowJacobian_wordLp_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {P t : ℝ}, 2 ≤ P →
    ∀ {X : SpaceTime → Space} {ρ : SpaceTime → ℝ},
    ContDiff ℝ ∞ (fun x : Space => X (t,x)) →
    ContDiff ℝ ∞ (fun x : Space => lagrangianMass X ρ (t,x)) →
    (∀ x, lagrangianMass X ρ (t,x) ∈ Icc P⁻¹ P) →
    ∀ {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ {B₀ B₁ : ℝ}, 0 < B₀ → 0 < B₁ →
    let f (x : Space) := spatialOperatorEntries (velocityJacobian X (t,x)-1)
    let w (x : Space) := lagrangianMass X ρ (t,x)
    (CoordinateL2Bound f b B₀ ∧ CoordinateL2Bound (fun x => w x-1) b B₀) →
    (CoordinateL2Bound f m B₁ ∧ CoordinateL2Bound (fun x => w x-1) m B₁) →
    let M (j : ℕ) := P^(4*(j+1))*Real.exp (8*((j:ℝ)+1)^3)*(3:ℝ)^j
    CoordinateL2Bound (fun x => spatialOperatorEntries (massScaledFlowJacobian X ρ (t,x)-1)) m
      ((1+C*(M m+(2:ℝ)^m*max (M m) (M b)*B₀))*B₁) := by
  obtain ⟨C,hC,hNorm⟩ := exists_flowScaledMatrix_power_wordLp_bound
  refine ⟨C,hC,?_⟩
  intro P t hP X ρ hX hw hRange b m hb hm B₀ B₁ hB₀ hB₁ f w hLo hHi M
  have hf : ContDiff ℝ ∞ f :=
    spatialOperatorEntries.contDiff.comp ((hX.fderiv_right (by simp)).sub contDiff_const)
  have hTrue : (fun x => spatialOperatorEntries (massScaledFlowJacobian X ρ (t,x)-1)) =
      fun x => spatialOperatorEntries ((w x)^(-(1/2 : ℝ)) • velocityJacobian X (t,x)-1) := by
    funext x
    have hw₀ : 0 ≤ w x := ((inv_pos.mpr (zero_lt_two.trans_le hP)).trans_le (hRange x).1).le
    rw [Real.rpow_neg hw₀,← Real.sqrt_eq_rpow]
    rfl
  rw [hTrue]
  exact hNorm hP (p := -(1/2 : ℝ)) (by norm_num)
    (fun x => velocityJacobian X (t,x)) w hf hw hRange hb hm hB₀ hB₁
    (fun I hI => ⟨(hLo.1 I hI).1,(hLo.2 I hI).1,(hLo.1 I hI).2,(hLo.2 I hI).2⟩)
    (fun I hI => ⟨(hHi.1 I hI).1,(hHi.2 I hI).1,(hHi.1 I hI).2,(hHi.2 I hI).2⟩)

end ChaplyginBlowup.Acoustic
