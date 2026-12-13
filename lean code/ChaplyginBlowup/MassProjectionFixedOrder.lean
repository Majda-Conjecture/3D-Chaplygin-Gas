import ChaplyginBlowup.MassGradientSpatialRegularity
import ChaplyginBlowup.MassProjectionFixedComparison
import ChaplyginBlowup.WeakMultiplierTameNorm

/-! The fixed-coordinate mass projection estimate through an arbitrary
fixed number of derivatives. Only bounded coefficient derivatives are
used here, including at the first order in the supplement. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Helmholtz

open Acoustic TimeSobolev Variational

set_option maxHeartbeats 9000000 in
theorem exists_massProjection_fixed_word_bounds {m : ℕ}
    {ρ : Space → ℝ} (hρ : ContDiff ℝ ∞ ρ) {κ d B : ℝ} (hκ : 0 < κ)
    (hRange : ∀ x, κ ≤ ρ x ∧ ρ x ≤ d) (hB : 0 ≤ B)
    (hAs : ∀ l : List Space, l.length ≤ m →
      MemLp (orderedDerivative l (densityOperator ρ)) ∞ (volume : Measure Space))
    (hCs : ∀ l : List Space, l.length < m →
      ContDiff ℝ 1 (orderedDerivative l (densityOperator ρ)) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ (orderedDerivative l (densityOperator ρ)) x‖ ≤ D)
    (hCap : ∀ I : List (Fin 3), I ≠ [] → I.length ≤ m → ∀ᵐ x ∂(volume : Measure Space),
      ‖orderedDerivative (I.map axis) (densityOperator ρ) x‖ ≤ B)
    (q : List Space → SpatialL2) (hq : HasSpatialWeakDerivativesTo m q)
    {F : ℝ} (hF : 0 ≤ F) (hSrc : ∀ I : List (Fin 3), I.length ≤ m → ‖q (I.map axis)‖ ≤ F) :
    let C := (1+(2:ℝ)^m*B/κ)^m*((κ+d)/κ)
    ∃ (u : List Space → SpatialL2) (J : SpatialL2 →L[ℝ] Fields (massMeasure ρ)),
      HasSpatialWeakDerivativesTo m u ∧
      (∀ v : SpatialL2, (J v : Space → Space) =ᵐ[massMeasure ρ] v) ∧
      J (u []) = projection (massMeasure ρ) (J (q [])) ∧
      ∀ I : List (Fin 3), I.length ≤ m →
        ‖(q-u) (I.map axis)‖ ≤ C*F ∧ ‖u (I.map axis)‖ ≤ (1+C)*F := by
  intro C
  have hd : 0 ≤ d := hκ.le.trans ((hRange 0).1.trans (hRange 0).2)
  have hρnorm (x : Space) : ‖ρ x‖ ≤ d := by
    rw [Real.norm_of_nonneg (hκ.le.trans (hRange x).1)]
    exact (hRange x).2
  have hρmem : MemLp ρ ∞ (volume : Measure Space) :=
    memLp_top_of_bound hρ.continuous.aestronglyMeasurable d (Eventually.of_forall hρnorm)
  let A (l : List Space) : SpatialL2 →L[ℝ] SpatialL2 :=
    if hl : l.length ≤ m then spatialCoefficientL2 (hAs l hl) else 0
  let W := gradientSpace (volume : Measure Space)
  obtain ⟨u,hu,hBalance,hFixed⟩ := exists_massGradient_spatialWeakDerivatives m hρmem hκ
    (Eventually.of_forall fun x => (hRange x).1) hAs hCs q hq
  obtain ⟨J,_,hJ,hProj⟩ := exists_massProjection_fixedComparison hρ.continuous hκ hd
    (fun x => (hRange x).1) (fun x => (hRange x).2)
  refine ⟨u,J,hu,hJ,hProj (q []) (u []) (hFixed [] (Nat.zero_le _)).1 hBalance,?_⟩
  have hA₀ : ‖A []‖ ≤ d := by
    rw [show A [] = spatialCoefficientL2 (hAs [] (Nat.zero_le _)) from dif_pos (Nat.zero_le _)]
    apply spatialCoefficientL2_norm_le _ hd
    apply Eventually.of_forall
    intro x
    change ‖ρ x • (ContinuousLinearMap.id ℝ Space)‖ ≤ d
    simpa only [norm_smul,norm_id,mul_one] using hρnorm x
  have hA (I : List (Fin 3)) (hI₀ : I ≠ []) (hI : I.length ≤ m) : ‖A (I.map axis)‖ ≤ B := by
    have h := show (I.map axis).length ≤ m by simpa only [List.length_map] using hI
    rw [show A (I.map axis) = spatialCoefficientL2 (hAs (I.map axis) h) from dif_pos h]
    exact spatialCoefficientL2_norm_le _ hB (hCap I hI₀ hI)
  let V := q-u
  let R := (2:ℝ)^m*B/κ
  let S := ((κ+d)/κ)*F
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hOrder (I : List (Fin 3)) (hI : I.length ≤ m) :
      ‖V (I.map axis)‖ ≤ S+‖spatialWeakCommutator A V (I.map axis)‖/κ := by
    let l := I.map axis
    have hl : l.length ≤ m := by simpa only [l,List.length_map] using hI
    have hCo : κ*‖u l‖ ≤ ‖W.starProjection (A [] (q l)+spatialWeakCommutator A V l)‖ :=
      (hFixed l hl).2.2
    have hLe := (hCo.trans (W.norm_starProjection_apply_le _)).trans ((norm_add_le _ _).trans
      (add_le_add ((A []).le_of_opNorm_le hA₀ (q l)) le_rfl))
    have hProd : ‖V l‖*κ ≤ (κ+d)*F+‖spatialWeakCommutator A V l‖ := calc
      _ ≤ (‖q l‖+‖u l‖)*κ := mul_le_mul_of_nonneg_right (norm_sub_le _ _) hκ.le
      _ = κ*‖q l‖+κ*‖u l‖ := by ring
      _ ≤ κ*‖q l‖+(d*‖q l‖+‖spatialWeakCommutator A V l‖) := add_le_add_right hLe _
      _ = (κ+d)*‖q l‖+‖spatialWeakCommutator A V l‖ := by ring
      _ ≤ (κ+d)*F+‖spatialWeakCommutator A V l‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hSrc I hI) (add_nonneg hκ.le hd)) le_rfl
    calc
      _ ≤ ((κ+d)*F+‖spatialWeakCommutator A V l‖)/κ := (le_div_iff₀ hκ).mpr hProd
      _ = _ := by dsimp only [S]; rw [add_div]; ring
  have hBound (j : ℕ) (hj : j ≤ m) : ∀ I : List (Fin 3), I.length ≤ j →
      ‖V (I.map axis)‖ ≤ (1+R)^j*S := by
    induction j with
    | zero =>
      intro I hI
      have hNil : I = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hI)
      subst I
      simpa only [List.map_nil,spatialWeakCommutator_nil,norm_zero,zero_div,add_zero,pow_zero,one_mul]
        using hOrder [] (Nat.zero_le _)
    | succ j ih =>
      intro I hI
      let M := (1+R)^j*S
      have hM : S ≤ M := le_mul_of_one_le_left hS (one_le_pow₀ (le_add_of_nonneg_right hR))
      have hM₀ := hS.trans hM
      have hNext : (1+R)^(j+1)*S = M+R*M := by rw [pow_succ']; dsimp only [M]; ring
      rw [hNext]
      have hj' : j ≤ m := (Nat.le_succ _).trans hj
      rcases le_or_gt I.length j with hOld | hNew
      · exact (ih hj' I hOld).trans (le_add_of_nonneg_right (mul_nonneg hR hM₀))
      have hIm := hI.trans hj
      have hComm := norm_spatialWeakCommutator_le_of_operatorBound A V I hB hM₀
        (fun w hne hw => hA w hne (hw.trans hIm)) (fun k hk => by
          apply Finset.sup'_le
          intro w _
          exact ih hj' (List.ofFn w) (by rw [List.length_ofFn]; omega))
      have hTerm : ‖spatialWeakCommutator A V (I.map axis)‖/κ ≤ R*M := calc
        _ ≤ ((2:ℝ)^m*B*M)/κ :=
          div_le_div_of_nonneg_right (hComm.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hIm) hB) hM₀)) hκ.le
        _ = _ := by dsimp only [R]; ring
      exact (hOrder I hIm).trans (add_le_add hM hTerm)
  intro I hI
  have hv : ‖V (I.map axis)‖ ≤ C*F := (hBound m le_rfl I hI).trans_eq (by dsimp only [C,R,S]; ring)
  refine ⟨hv,?_⟩
  have huEq : u (I.map axis) = q (I.map axis)-V (I.map axis) := by
    change u (I.map axis) = q (I.map axis)-(q (I.map axis)-u (I.map axis))
    abel
  rw [huEq]
  exact (norm_sub_le _ _).trans ((add_le_add (hSrc I hI) hv).trans_eq (by ring))

end ChaplyginBlowup.Helmholtz
