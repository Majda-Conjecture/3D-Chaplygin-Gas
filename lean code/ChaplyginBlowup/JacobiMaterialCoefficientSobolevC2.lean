import ChaplyginBlowup.JacobiMaterialCoefficientSobolev
import ChaplyginBlowup.JacobiMaterialCoefficientComponentsC2
import ChaplyginBlowup.JacobiSkewMaterialBoundC2
import ChaplyginBlowup.JacobiDriftMaterialBoundC2
import ChaplyginBlowup.JacobiBesselValueFiniteRegularity

/-! The material derivatives in the ordinary \(G_0\) source are
the original skew and weight coefficients of \(G_1\). The estimate
uses one high norm of the background, including the derivative of
the momentum residual. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev

set_option maxHeartbeats 24500000 in
theorem exists_jacobiMaterialCoefficients_wordLp_bound_of_contDiffTwo :
    ∃ C : ℝ, 0 < C ∧
    ∀ {I : Set ℝ} (hI : IsOpen I) (t : ℝ), t ∈ I →
    ∀ {v : SpaceTime → Space} {h : SpaceTime → ℝ},
    ContDiffOn ℝ 2 v (I ×ˢ (univ : Set Space)) → ContDiffOn ℝ 2 h (I ×ˢ (univ : Set Space)) →
    ContDiff ℝ ∞ (fun x => v (t,x)) →
    ContDiff ℝ ∞ (fun x => spatialGradient h (t,x)) →
    ContDiff ℝ ∞ (fun x => materialDerivative v v (t,x)+spatialGradient h (t,x)) →
    ∀ (a : ℝ) {R : ℝ}, 0 < R → ∀ (b m : ℕ), 4 ≤ b → b ≤ m →
    ∀ {V₀ V₁ Nₕ Nₑ : ℝ}, 0 < V₀ → 0 ≤ V₁ → 0 ≤ Nₕ → 0 ≤ Nₑ →
    let f (x : Space) := v (t,x)
    let H (x : Space) := spatialGradient h (t,x)
    let e (x : Space) := materialDerivative v v (t,x)+H x
    Tendsto e (cocompact Space) (𝓝 0) →
    (∀ n ≤ m+1, MemLp (iteratedFDeriv ℝ n f) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ n f) 2 volume ≤ V₁) →
    (∀ n ≤ b+1, lpNorm (iteratedFDeriv ℝ n f) 2 volume ≤ V₀) →
    (∀ l : List (Fin 3), l.length ≤ m →
      MemLp (orderedDerivative (l.map axis) H) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (l.map axis) H) 2 volume ≤ Nₕ) →
    (∀ l : List (Fin 3), l.length ≤ m →
      MemLp (orderedDerivative (l.map axis) (fderiv ℝ e)) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (l.map axis) (fderiv ℝ e)) 2 volume ≤ Nₑ) →
    let W (k : ℕ) := (1+|a|)*(max 1 (R⁻¹))^(k+2)*(2:ℝ)^((k+2)^2+k)
    let B := (2:ℝ)^m*W m*(Nₑ+Nₕ+(1+2*V₀)*V₁)
    let DC (i j : Fin 3) (x : Space) :=
      let F := jacobiBesselValueCoefficient a R v i (true,j)
      Complex.ofReal (directional (1,0) F (t,x))+∑ k : Fin 3,
        partialCoeff (axis k) (fun y => (F (t,y) : ℂ)) x*(v (t,x) k : ℂ)
    let Dg (i : Fin 3) (x : Space) := Complex.ofReal (materialDerivative v (fun z => conjugatingLogGradient a R z.2 i) (t,x))
    ∀ (l : List (Fin 3)), l.length ≤ m →
      (∀ i j, MemLp (orderedDerivative (l.map axis) (DC i j)) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (l.map axis) (DC i j)) 2 volume ≤ C*B) ∧
      ∀ i, MemLp (orderedDerivative (l.map axis) (Dg i)) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (l.map axis) (Dg i)) 2 volume ≤ C*B := by
  obtain ⟨S,hS,hSkew⟩ := exists_materialVelocitySkew_wordLp_bound_of_contDiffTwo
  obtain ⟨D,hD,hDrift⟩ := exists_materialWeightDrift_wordLp_bound_of_contDiffTwo
  let P (i j : Fin 3) := Complex.ofRealCLM.comp (EuclideanSpace.proj (i,j) : SpatialMatrixEntries →L[ℝ] ℝ)
  let Q (i j : Fin 3) := (axis j i) • Complex.ofRealCLM
  let U (i : Fin 3) := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  let E := ∑ i : Fin 3, ∑ j : Fin 3, (‖P i j‖+‖Q i j‖)
  let A := 1+(∑ i : Fin 3, ‖U i‖)+E
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    add_nonneg (norm_nonneg (P i j)) (norm_nonneg (Q i j))
  have hA : 0 < A := by dsimp only [A]; positivity
  have hAP (i j : Fin 3) : ‖P i j‖+‖Q i j‖ ≤ A := calc
    _ ≤ ∑ k : Fin 3, (‖P i k‖+‖Q i k‖) := Finset.single_le_sum
      (fun k _ => add_nonneg (norm_nonneg (P i k)) (norm_nonneg (Q i k))) (Finset.mem_univ j)
    _ ≤ E := Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg fun n _ =>
        add_nonneg (norm_nonneg (P k n)) (norm_nonneg (Q k n))) (Finset.mem_univ i)
    _ ≤ A := le_add_of_nonneg_left (by positivity)
  have hAU (i : Fin 3) : ‖U i‖ ≤ A := calc
    _ ≤ ∑ j : Fin 3, ‖U j‖ := Finset.single_le_sum (fun j _ => norm_nonneg (U j)) (Finset.mem_univ i)
    _ ≤ 1+(∑ j : Fin 3, ‖U j‖) := le_add_of_nonneg_left zero_le_one
    _ ≤ A := le_add_of_nonneg_right hE
  have hC : 0 < A*(S+D+3) := mul_pos hA (by positivity)
  refine ⟨A*(S+D+3),hC,?_⟩
  intro I hI t ht v h hv hh hf hHs hEs a R hR b m hb hbm V₀ V₁ Nₕ Nₑ hV₀ hV₁ hNₕ hNₑ f H e
    hFar hVhi hVlo hH hEjet W B DC Dg l hl
  let O := I ×ˢ (univ : Set Space)
  have hO : IsOpen O := hI.prod isOpen_univ
  have hIn (x : Space) : (t,x) ∈ O := ⟨ht,mem_univ x⟩
  have hV (x : Space) : DifferentiableAt ℝ v (t,x) :=
    (hv.contDiffAt (hO.mem_nhds (hIn x))).differentiableAt (by norm_num)
  have hΩ (x : Space) : DifferentiableAt ℝ (velocitySkew v) (t,x) :=
    ((velocitySkew_contDiffOn_one_of_contDiffTwo hO hv).contDiffAt
      (hO.mem_nhds (hIn x))).differentiableAt one_ne_zero
  have hAccel : ContDiff ℝ ∞ (fun x => materialDerivative v v (t,x)) := by
    have h := hEs.sub hHs
    change ContDiff ℝ ∞ (fun x => (materialDerivative v v (t,x)+H x)-H x) at h
    simpa only [add_sub_cancel_right] using h
  have hBS := spatialOperatorEntries.contDiff.comp
    (materialDerivative_velocitySkew_contDiff_slice hO hIn hv hh hf hEs)
  have hCS := materialDerivative_weightDrift_contDiff_slice hV a hR hf hAccel
  have hVword (l' : List (Fin 3)) (hl' : l'.length ≤ m) :
      MemLp (orderedDerivative (l'.map axis) f) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (l'.map axis) f) 2 volume ≤ V₁ := by
    have h := hVhi l'.length (hl'.trans (Nat.le_succ _))
    have h' := orderedCoordinate_norm_le_iterated hf l' h.1
    exact ⟨h'.1,h'.2.trans h.2⟩
  have hVword₀ (l' : List (Fin 3)) (hl' : l'.length ≤ b) :
      lpNorm (orderedDerivative (l'.map axis) f) 2 volume ≤ V₀ := by
    have h := hVhi l'.length (hl'.trans (hbm.trans (Nat.le_succ _)))
    exact (orderedCoordinate_norm_le_iterated hf l' h.1).2.trans
      (hVlo l'.length (hl'.trans (Nat.le_succ _)))
  have hSk := hSkew hI t ht hv hh hf hEs b m hb hbm hV₀ hVhi hVlo l hl (hEjet l hl)
  have hDr := hDrift hI t ht (h := h) (hv.of_le (by norm_num)) hf hHs hEs a hR b m hb hbm hV₀ hNₑ
    hFar hVword hVword₀ hH hEjet l hl
  have hWt := orderedDerivative_materialLogGradient_lpNorm a hR v t hf hVword l hl
  let X := Nₑ+Nₕ+(1+2*V₀)*V₁
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hW₁ (k : ℕ) : 1 ≤ W k := by
    dsimp only [W]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (abs_nonneg a)) (one_le_pow₀ (le_max_left 1 _)))
      (one_le_pow₀ (by norm_num))
  have hWbm : W b ≤ W m := by
    dsimp only [W]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_max_left 1 _) (Nat.add_le_add_right hbm 2)) (by positivity)
    · apply pow_le_pow_right₀ (by norm_num)
      exact Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right hbm 2) _) hbm
    · positivity
    · positivity
  have hB : 0 ≤ B := by dsimp only [B,W]; positivity
  have h₂ : (2:ℝ)^l.length ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hl
  have h₂₁ : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  have hXsk : Nₑ+V₁*V₀ ≤ X := by
    dsimp only [X]
    nlinarith only [hNₕ,hV₁,mul_nonneg hV₀.le hV₁]
  have hSk' : _ ≤ S*B := hSk.2.trans (mul_le_mul_of_nonneg_left (calc
      _ ≤ (2:ℝ)^m*Nₑ+(2:ℝ)^m*V₁*V₀ := add_le_add
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h₂₁ hNₑ)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hV₁) hV₀.le)
      _ = (2:ℝ)^m*(Nₑ+V₁*V₀) := by ring
      _ ≤ (2:ℝ)^m*X := mul_le_mul_of_nonneg_left hXsk (by positivity)
      _ ≤ B := by
        change (2:ℝ)^m*X ≤ (2:ℝ)^m*W m*X
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hX (hW₁ m)) (by positivity)) hS.le)
  have hW₀ (k : ℕ) : 0 ≤ W k := zero_le_one.trans (hW₁ k)
  have hRest : Nₕ+Nₑ+2*(V₀*V₁) ≤ X := by dsimp only [X]; nlinarith only [hV₁]
  have hDrBase : (2:ℝ)^l.length*(W m*(Nₕ+Nₑ)+(W b+W m)*(V₀*V₁)) ≤ B := calc
    _ ≤ (2:ℝ)^m*(W m*(Nₕ+Nₑ)+(W m+W m)*(V₀*V₁)) :=
      mul_le_mul h₂ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (add_le_add hWbm le_rfl) (mul_nonneg hV₀.le hV₁)))
        (add_nonneg (mul_nonneg (hW₀ _) (add_nonneg hNₕ hNₑ))
          (mul_nonneg (add_nonneg (hW₀ _) (hW₀ _)) (mul_nonneg hV₀.le hV₁))) (by positivity)
    _ = (2:ℝ)^m*W m*(Nₕ+Nₑ+2*(V₀*V₁)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hRest (mul_nonneg (by positivity) (hW₀ m))
  have hDr' : _ ≤ D*B := hDr.2.trans (by
    change D*(2:ℝ)^l.length*(W m*(Nₕ+Nₑ)+(W b+W m)*(V₀*V₁)) ≤ D*B
    rw [mul_assoc D]
    exact mul_le_mul_of_nonneg_left hDrBase hD.le)
  have hWcoef : (3*|a|)*(max 1 (R⁻¹))^(m+2)*(2:ℝ)^((m+2)^2) ≤ 3*W m := calc
    _ ≤ (3*(1+|a|))*(max 1 (R⁻¹))^(m+2)*(2:ℝ)^((m+2)^2+m) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by norm_num)) (by positivity))
        (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)) (by positivity) (by positivity)
    _ = _ := by dsimp only [W]; ring
  have hWt' : _ ≤ 3*B := hWt.2.trans (calc
      _ ≤ (2:ℝ)^m*((3*|a|)*(max 1 (R⁻¹))^(m+2)*(2:ℝ)^((m+2)^2))*V₁ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity)) hV₁
      _ ≤ (2:ℝ)^m*(3*W m)*V₁ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWcoef (by positivity)) hV₁
      _ = 3*((2:ℝ)^m*W m)*V₁ := by ring
      _ ≤ 3*B := by
        change 3*((2:ℝ)^m*W m)*V₁ ≤ 3*((2:ℝ)^m*W m*X)
        have hVx : V₁ ≤ X := by dsimp only [X]; nlinarith only [hNₑ,hNₕ,mul_nonneg hV₀.le hV₁]
        rw [mul_assoc (3:ℝ)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVx (mul_nonneg (by positivity) (hW₀ m))) (by norm_num))
  constructor
  · intro i j
    have hEq : DC i j = fun x => Complex.ofReal (materialDerivative v (jacobiBesselValueCoefficient a R v i (true,j)) (t,x)) :=
      funext fun x => jacobiBesselMaterialCoefficient_eq_of_C1 hO i (true,j) (hIn x)
        (jacobiBesselValueCoefficient_contDiffOn_one hI.uniqueDiffOn hv a hR i (true,j))
    rw [hEq]
    have h := norm_materialJacobiBesselSkewCoefficient_word_le_of_differentiable hV hΩ a hR i j (l.map axis)
      hBS hCS hSk.1 hDr.1
    refine ⟨h.1,h.2.trans ?_⟩
    have hP : ‖P i j‖ ≤ A := (le_add_of_nonneg_right (norm_nonneg (Q i j))).trans (hAP i j)
    have hQ : ‖Q i j‖ ≤ A := (le_add_of_nonneg_left (norm_nonneg (P i j))).trans (hAP i j)
    calc
      _ ≤ A*(S*B)+A*(D*B) :=
        add_le_add (mul_le_mul hP hSk' lpNorm_nonneg hA.le) (mul_le_mul hQ hDr' lpNorm_nonneg hA.le)
      _ = (A*(S+D))*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)) hA.le) hB
  · intro i
    have h := norm_materialJacobiBesselWeightCoefficient_word_le a hR v t hf i 0 (l.map axis) hWt.1
    refine ⟨h.1,h.2.trans ?_⟩
    calc
      _ ≤ A*(3*B) := mul_le_mul (hAU i) hWt' lpNorm_nonneg hA.le
      _ = (A*3)*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (add_nonneg hS.le hD.le)) hA.le) hB

end ChaplyginBlowup.Acoustic
