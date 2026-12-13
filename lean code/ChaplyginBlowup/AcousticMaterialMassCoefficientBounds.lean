import ChaplyginBlowup.AcousticPressureSoundSpeedBudget
import ChaplyginBlowup.SmoothBilinearSobolev
import ChaplyginBlowup.AcousticFeedbackPerturbation
import ChaplyginBlowup.AcousticPhysicalCoefficientNorms
import ChaplyginBlowup.AcousticBesselInputTimeBounds

/-! The decaying coefficients of the scalar material remainder. The
gradient of the sound speed is multiplied by a constant term and one
Sobolev perturbation. The logarithmic weight is fixed. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 2400000 in
theorem exists_materialMassCoefficient_wordLp_bounds :
    ∃ C : ℝ, 0 < C ∧
    ∀ {P a R : ℝ}, 2 ≤ P → 0 < R → ∀ {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ (t : ℝ) (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let cₛ (x : Space) := c (t,x)
    let vₛ (x : Space) := v (t,x)
    let γₛ (x : Space) := γ (t,x)
    (∀ x, DifferentiableAt ℝ c (t,x)) → (∀ x, cₛ x ∈ Icc P⁻¹ P) →
    ContDiff ℝ ∞ cₛ → ContDiff ℝ ∞ vₛ → ContDiff ℝ ∞ γₛ →
    ∀ {N₀ N₁ : ℝ}, 0 < N₀ → 0 < N₁ →
    (∀ k ≤ m+1, MemLp (iteratedFDeriv ℝ k (fun x => cₛ x-1)) 2 (volume : Measure Space)) →
    (∀ k ≤ b+1, lpNorm (iteratedFDeriv ℝ k (fun x => cₛ x-1)) 2 volume ≤ N₀) →
    (∀ k ≤ m+1, lpNorm (iteratedFDeriv ℝ k (fun x => cₛ x-1)) 2 volume ≤ N₁) →
    (∀ k ≤ b, MemLp (iteratedFDeriv ℝ k vₛ) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ k vₛ) 2 volume ≤ N₀ ∧
      MemLp (iteratedFDeriv ℝ k γₛ) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ k γₛ) 2 volume ≤ N₀) →
    (∀ k ≤ m, MemLp (iteratedFDeriv ℝ k vₛ) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ k vₛ) 2 volume ≤ N₁ ∧
      MemLp (iteratedFDeriv ℝ k γₛ) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ k γₛ) 2 volume ≤ N₁) →
    let g := conjugatingLogGradient a R
    let A (i : Fin 3 ⊕ Bool) (x : Space) : ℂ :=
      match i with
      | .inl j => (-(cₛ x)⁻¹*spatialGradient c (t,x) j : ℝ)
      | .inr false => ((cₛ x)⁻¹-1 : ℝ)
      | .inr true => (⟪vₛ x,g x⟫_ℝ+γₛ x : ℝ)
    let V (k : ℕ) := P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)
    let W (k : ℕ) := |a| *(max 1 (R⁻¹))^(k+1)*(2:ℝ)^((k+1)^2)
    let B (k : ℕ) (N : ℝ) :=
      (V k+(1+(2:ℝ)^k*‖innerSL ℝ (E := Space)‖*W k)+
        (1+(2:ℝ)^k*C*‖ContinuousLinearMap.mul ℝ ℝ‖*(V k+V b)*N₀))*N
    (∀ i, ContDiff ℝ ∞ (A i)) ∧
    (∀ i (I : List (Fin 3)), I.length ≤ b →
      lpNorm (orderedDerivative (I.map axis) (A i)) 2 volume ≤ B b N₀) ∧
    (∀ i (I : List (Fin 3)), I.length ≤ m →
      MemLp (orderedDerivative (I.map axis) (A i)) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (I.map axis) (A i)) 2 volume ≤ B m N₁) ∧
    ∃ E : (Fin 3 ⊕ Bool) → List Space → Sobolev.SpatialL2,
      (∀ i l, l.length ≤ m → (E i l : Space → ℂ) =ᵐ[volume] orderedDerivative l (A i)) ∧
      (∀ i, HasSpatialWeakDerivativesTo m (E i)) ∧
      (∀ i k, k ≤ b → spatialWordMaximum (E i) k ≤ B b N₀) ∧
      ∀ i k, k ≤ m → spatialWordMaximum (E i) k ≤ B m N₁ := by
  obtain ⟨C,hC,hMul⟩ := exists_tame_smoothBilinear_wordLp_bound (K := ℝ) (L := ℝ) (E := ℝ)
  refine ⟨C,hC,?_⟩
  intro P a R hP hR b m hb hbm t c γ v cₛ vₛ γₛ hDiff hRange hc hv hγ N₀ N₁ hN₀ hN₁
    hCmem hClow hChigh hvglo hvghi g A V W B
  let c₀ (x : Space) := cₛ x-1
  let ρ (x : Space) := (cₛ x)⁻¹-1
  let ξ (i : Fin 3) := directional (axis i) c₀
  let L := ContinuousLinearMap.mul ℝ ℝ
  let J := innerSL ℝ (E := Space)
  have hPos (x : Space) : 0 < cₛ x := (inv_pos.mpr (zero_lt_two.trans_le hP)).trans_le (hRange x).1
  have hC₀ : ContDiff ℝ ∞ c₀ := hc.sub contDiff_const
  have hρ : ContDiff ℝ ∞ ρ := (hc.inv fun x => (hPos x).ne').sub contDiff_const
  have hξ (i : Fin 3) : ContDiff ℝ ∞ (ξ i) :=
    contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ hC₀.contDiffOn)
  have hξeq (i : Fin 3) (x : Space) : ξ i x = spatialGradient c (t,x) i := by
    change directional (axis i) (fun y => c (t,y)-1) x = _
    rw [directional,fderiv_sub_const,spatialGradient_slice (hDiff x),← inner_gradient_left,Newtonian.inner_axis]
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR
  let denote (i : Fin 3 ⊕ Bool) (x : Space) : ℝ :=
    match i with
    | .inl j => -(ξ j x+ρ x*ξ j x)
    | .inr false => ρ x
    | .inr true => J (g x) (vₛ x)+γₛ x
  have hDenote (i : Fin 3 ⊕ Bool) : A i = Complex.ofRealCLM ∘ denote i := by
    funext x
    cases i with
    | inl j =>
      change ((-(cₛ x)⁻¹*spatialGradient c (t,x) j : ℝ):ℂ) = (-(ξ j x+ρ x*ξ j x):ℝ)
      rw [hξeq]
      congr 1
      dsimp only [ρ]
      ring
    | inr i =>
      cases i
      · rfl
      · change ((⟪vₛ x,g x⟫_ℝ+γₛ x : ℝ):ℂ) = (⟪g x,vₛ x⟫_ℝ+γₛ x : ℝ)
        rw [real_inner_comm (g x) (vₛ x)]
  have hSmooth (i : Fin 3 ⊕ Bool) : ContDiff ℝ ∞ (denote i) := by
    cases i with
    | inl j => exact ((hξ j).add (hρ.mul (hξ j))).neg
    | inr i =>
      cases i
      · exact hρ
      · exact (hg.inner ℝ hv).add hγ
  have hOrder {k : ℕ} (hbk : b ≤ k) (hkm : k ≤ m) {N : ℝ} (hN : 0 < N)
      (hCnorm : ∀ j ≤ k+1, lpNorm (iteratedFDeriv ℝ j c₀) 2 volume ≤ N)
      (hFields : ∀ j ≤ k, MemLp (iteratedFDeriv ℝ j vₛ) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j vₛ) 2 volume ≤ N ∧
        MemLp (iteratedFDeriv ℝ j γₛ) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j γₛ) 2 volume ≤ N) (i : Fin 3 ⊕ Bool)
      (I : List (Fin 3)) (hI : I.length ≤ k) :
      MemLp (orderedDerivative (I.map axis) (A i)) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (I.map axis) (A i)) 2 volume ≤ B k N := by
    have hρbound := inverseSoundDensity_coefficient_bounds hP (show 0 < b by omega) hbk hRange hc
      hN₀ hN (fun j hj => hCmem j (by omega)) (fun j hj => hClow j (by omega))
      (fun j hj => hCnorm j (by omega))
    have hρdata (d : List (Fin 3)) (hd : d.length ≤ k) :
        MemLp (orderedDerivative (d.map axis) ρ) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (d.map axis) ρ) 2 volume ≤ V k*N :=
      ⟨hρbound.2.1 (d.map axis) (by simpa only [List.length_map] using hd),hρbound.2.2.2 d hd⟩
    have hξdata (j : Fin 3) (r : ℕ) (hr : r ≤ m) {N' : ℝ}
        (hN' : ∀ d ≤ r+1, lpNorm (iteratedFDeriv ℝ d c₀) 2 volume ≤ N')
        (d : List (Fin 3)) (hd : d.length ≤ r) :
        let D := orderedDerivative (d.map axis) (ξ j)
        MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ N' := by
      have hEq : orderedDerivative (d.map axis) (ξ j) = orderedDerivative ((j::d).map axis) c₀ :=
        funext fun x => orderedDerivative_directional isOpen_univ _ _ hC₀.contDiffOn (mem_univ x)
      have hm' : (j::d).length ≤ m+1 := by simp only [List.length_cons]; omega
      have h := orderedCoordinate_norm_le_iterated hC₀ (j::d) (hCmem _ hm')
      dsimp only
      rw [hEq]
      exact ⟨h.1,h.2.trans (hN' _ (by simp only [List.length_cons]; omega))⟩
    have hOnes : 0 ≤ V k := by dsimp only [V]; positivity
    have hLow : 0 ≤ V b := by dsimp only [V]; positivity
    have hW₀ : 0 ≤ W k := by dsimp only [W]; positivity
    have hPpow : (2:ℝ)^I.length ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hI
    have H : MemLp (orderedDerivative (I.map axis) (denote i)) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (I.map axis) (denote i)) 2 volume ≤ B k N := by
      cases i with
      | inl j =>
        have hProd := hMul ρ (ξ j) hρ (hξ j) L hb hbk (mul_pos (by dsimp only [V]; positivity) hN₀) hN₀
          (fun d hd => ⟨(hρdata d hd).1,(hξdata j k hkm hCnorm d hd).1,(hρdata d hd).2,
            (hξdata j k hkm hCnorm d hd).2⟩)
          (fun d hd => ⟨hρbound.2.2.1 d hd,(hξdata j b (hbk.trans hkm) hClow d hd).2⟩) I hI
        have hFirst := hξdata j k hkm hCnorm I hI
        have hEq : orderedDerivative (I.map axis) (denote (.inl j)) =
            -(orderedDerivative (I.map axis) (ξ j)+orderedDerivative (I.map axis) (fun x => ρ x*ξ j x)) := by
          funext x
          rw [show denote (.inl j) = (fun y => 0-(ξ j y+ρ y*ξ j y)) from
            funext fun y => (zero_sub _).symm]
          rw [orderedDerivative_sub isOpen_univ _ contDiffOn_const ((hξ j).add (hρ.mul (hξ j))).contDiffOn
            (mem_univ x),orderedDerivative_zero]
          change 0-orderedDerivative (I.map axis) (fun y => ξ j y+ρ y*ξ j y) x =
            -(orderedDerivative (I.map axis) (ξ j) x+orderedDerivative (I.map axis) (fun y => ρ y*ξ j y) x)
          rw [zero_sub,orderedDerivative_add isOpen_univ _ (hξ j).contDiffOn (hρ.mul (hξ j)).contDiffOn
            (mem_univ x)]
        rw [hEq]
        have hProd' : MemLp (orderedDerivative (I.map axis) (fun x => ρ x*ξ j x)) 2 volume ∧
            lpNorm (orderedDerivative (I.map axis) (fun x => ρ x*ξ j x)) 2 volume ≤
              (2:ℝ)^I.length*(C*‖L‖*max ((V k*N)*N₀) ((V b*N₀)*N)) := hProd
        refine ⟨(hFirst.1.add hProd'.1).neg,?_⟩
        rw [lpNorm_neg]
        have hMax : max ((V k*N)*N₀) ((V b*N₀)*N) ≤ (V k+V b)*N₀*N := by
          rw [add_mul,add_mul]
          apply max_le
          · rw [mul_right_comm (V k) N N₀]
            exact le_add_of_nonneg_right (by positivity)
          · exact le_add_of_nonneg_left (by positivity)
        calc
          _ ≤ N+(2:ℝ)^I.length*(C*‖L‖*max (V k*N*N₀) (V b*N₀*N)) :=
            (lpNorm_add_le hFirst.1 (by norm_num)).trans (add_le_add hFirst.2 hProd'.2)
          _ ≤ N+(2:ℝ)^k*(C*‖L‖*((V k+V b)*N₀*N)) := add_le_add le_rfl
            (mul_le_mul hPpow (mul_le_mul_of_nonneg_left hMax (by positivity)) (by positivity) (by positivity))
          _ = (1+(2:ℝ)^k*C*‖L‖*(V k+V b)*N₀)*N := by ring
          _ ≤ B k N := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hN.le
      | inr i =>
        cases i
        · refine ⟨(hρdata I hI).1,(hρdata I hI).2.trans ?_⟩
          dsimp only [B]
          exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans
            (le_add_of_nonneg_right (by positivity))) hN.le
        · have hgb (d : List (Fin 3)) (hd : d.length ≤ k) (x : Space) :
              ‖orderedDerivative (d.map axis) g x‖ ≤ W k := by
            exact norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hR d hd x
          have hVdata (d : List (Fin 3)) (hd : d.length ≤ k) :
              MemLp (orderedDerivative (d.map axis) vₛ) 2 (volume : Measure Space) ∧
              lpNorm (orderedDerivative (d.map axis) vₛ) 2 volume ≤ N := by
            have h := hFields d.length hd
            have h' := orderedCoordinate_norm_le_iterated hv d h.1
            exact ⟨h'.1,h'.2.trans h.2.1⟩
          have hProd := orderedDerivative_boundedSmooth_product J hg hv hgb hVdata I hI
          have hGdatum := hFields I.length hI
          have hRest := orderedCoordinate_norm_le_iterated hγ I hGdatum.2.2.1
          let f (x : Space) := J (g x) (vₛ x)
          have hEq : orderedDerivative (I.map axis) (denote (.inr true)) =
              orderedDerivative (I.map axis) f+orderedDerivative (I.map axis) γₛ :=
            funext fun x => orderedDerivative_add isOpen_univ _ (hg.inner ℝ hv).contDiffOn hγ.contDiffOn (mem_univ x)
          rw [hEq]
          refine ⟨hProd.1.add hRest.1,?_⟩
          calc
            _ ≤ (2:ℝ)^I.length*(‖J‖*W k)*N+N := (lpNorm_add_le hProd.1 (by norm_num)).trans
              (add_le_add hProd.2 (hRest.2.trans hGdatum.2.2.2))
            _ ≤ (2:ℝ)^k*(‖J‖*W k)*N+N := add_le_add
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPpow (by positivity)) hN.le) le_rfl
            _ = (1+(2:ℝ)^k*‖J‖*W k)*N := by ring
            _ ≤ B k N := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hOnes).trans
              (le_add_of_nonneg_right (by positivity))) hN.le
    rw [hDenote]
    have h := orderedDerivative_linearLp Complex.ofRealCLM (hSmooth i) (I.map axis) H.1
    have hCast : ‖Complex.ofRealCLM‖ ≤ 1 := by
      apply Complex.ofRealCLM.opNorm_le_bound zero_le_one
      exact fun x => by simp only [Complex.ofRealCLM_apply,Complex.norm_real,one_mul,le_refl]
    exact ⟨h.1,h.2.trans (((mul_le_mul_of_nonneg_right hCast (lpNorm_nonneg)).trans_eq (one_mul _)).trans H.2)⟩
  have hA (i : Fin 3 ⊕ Bool) : ContDiff ℝ ∞ (A i) :=
    (hDenote i).symm ▸ Complex.ofRealCLM.contDiff.comp (hSmooth i)
  have hLow (i : Fin 3 ⊕ Bool) (l : List (Fin 3)) (hl : l.length ≤ b) :=
    (hOrder le_rfl hbm hN₀ hClow hvglo i l hl).2
  have hHigh := hOrder hbm le_rfl hN₁ hChigh hvghi
  have hMem (i : Fin 3 ⊕ Bool) (l : List (Fin 3)) (hl : l.length ≤ m) := (hHigh i l hl).1
  choose E hRep hWeak hFix hTop using fun i =>
    Sobolev.exists_smoothCoefficient_weakWords_with_bounds (hA i) hbm (hMem i)
      (hLow i) (fun l hl => (hHigh i l hl).2)
  exact ⟨hA,hLow,hHigh,E,hRep,hWeak,hFix,hTop⟩

end ChaplyginBlowup.Acoustic
