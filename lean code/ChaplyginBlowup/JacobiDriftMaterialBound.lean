import ChaplyginBlowup.JacobiWeightMaterialBound
import ChaplyginBlowup.SmoothBilinearSobolev

/-! The weighted drift uses the Hardy estimate on the momentum
residual, and a product of velocity with its logarithmic weight
derivative. The residual itself need not be square integrable. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 21000000 in
theorem exists_materialWeightDrift_wordLp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Set ℝ} (hI : IsOpen I) (t : ℝ), t ∈ I →
    ∀ {v : SpaceTime → Space} {h : SpaceTime → ℝ},
      ContDiffOn ℝ ∞ v (I ×ˢ (univ : Set Space)) → ContDiffOn ℝ ∞ h (I ×ˢ (univ : Set Space)) →
    ∀ (a : ℝ) {R : ℝ}, 0 < R → ∀ (b m : ℕ), 4 ≤ b → b ≤ m →
    ∀ {V₀ V₁ Nₕ Nₑ : ℝ}, 0 < V₀ → 0 ≤ Nₑ →
    let f (x : Space) := v (t,x)
    let H (x : Space) := spatialGradient h (t,x)
    let e (x : Space) := materialDerivative v v (t,x)+H x
    Tendsto e (cocompact Space) (𝓝 0) →
    (∀ J : List (Fin 3), J.length ≤ m →
      MemLp (orderedDerivative (J.map axis) f) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (J.map axis) f) 2 volume ≤ V₁) →
    (∀ J : List (Fin 3), J.length ≤ b → lpNorm (orderedDerivative (J.map axis) f) 2 volume ≤ V₀) →
    (∀ J : List (Fin 3), J.length ≤ m →
      MemLp (orderedDerivative (J.map axis) H) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (J.map axis) H) 2 volume ≤ Nₕ) →
    (∀ J : List (Fin 3), J.length ≤ m →
      MemLp (orderedDerivative (J.map axis) (fderiv ℝ e)) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (J.map axis) (fderiv ℝ e)) 2 volume ≤ Nₑ) →
    ∀ J : List (Fin 3), J.length ≤ m →
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    let D := orderedDerivative (J.map axis) (fun x =>
      materialDerivative v (fun z => ⟪v z,g z⟫_ℝ) (t,x))
    let K (k : ℕ) := (1+|a|)*(max 1 (R⁻¹))^(k+2)*(2:ℝ)^((k+2)^2+k)
    MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤ C*(2:ℝ)^J.length*(K m*(Nₕ+Nₑ)+(K b+K m)*(V₀*V₁)) := by
  obtain ⟨A,hA,hHardy⟩ := exists_residualLogGradient_inner_wordLp_bound
  obtain ⟨B,hB,hProduct⟩ := exists_tame_smoothBilinear_wordLp_bound (K := Space) (L := Space) (E := ℝ)
  let P := innerSL ℝ (E := Space)
  let C := 1+3*A+‖P‖+3*B*‖P‖
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro I hI t ht v h hv hh a R hR b m hb hbm V₀ V₁ Nₕ Nₑ hV₀ hNₑ f H e hDecay
    hV hVlow hH hE J hJ g D K
  let O := I ×ˢ (univ : Set Space)
  have hO : IsOpen O := hI.prod isOpen_univ
  have hSlice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : SpaceTime → E)
      (hu : ContDiffOn ℝ ∞ u O) : ContDiff ℝ ∞ (fun x : Space => u (t,x)) :=
    contDiffOn_univ.mp (hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht,mem_univ x⟩))
  have hf := hSlice v hv
  have hHₛ := hSlice (spatialGradient h) (spatialGradient_contDiffOn hO hh)
  have he : ContDiff ℝ ∞ e :=
    (hSlice (materialDerivative v v) (materialDerivative_contDiffOn hO hv hv)).add hHₛ
  let g₀ := conjugatingLogGradient a R
  have hg₀ : ContDiff ℝ ∞ g₀ := conjugatingLogGradient_contDiff a hR
  let G (x : Space) := materialDerivative v g (t,x)
  have hGₛ : ContDiff ℝ ∞ G := by
    rw [show G = fun x => fderiv ℝ g₀ x (f x) from funext fun x =>
      materialDerivative_conjugatingLogGradient a hR v (t,x)]
    exact (hg₀.fderiv_right (m := ∞) (by simp)).clm_apply hf
  have hV₁ : 0 ≤ V₁ := lpNorm_nonneg.trans (hV [] (by simp)).2
  have hNₕ : 0 ≤ Nₕ := lpNorm_nonneg.trans (hH [] (by simp)).2
  have hK (k : ℕ) : 0 < K k := by dsimp only [K]; positivity
  let L (k : ℕ) := |a| *(max 1 (R⁻¹))^(k+1)*(2:ℝ)^((k+1)^2)
  have hL (k : ℕ) : L k ≤ K k := by
    dsimp only [L,K]
    exact mul_le_mul
      (mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (pow_le_pow_right₀ (le_max_left 1 (R⁻¹)) (by omega)) (by positivity) (by positivity))
      (pow_le_pow_right₀ (by norm_num) (by nlinarith : (k+1)^2 ≤ (k+2)^2+k))
      (by positivity) (by positivity)
  have hGbd (k : ℕ) (hk : k ≤ m) {N : ℝ} (hN : 0 ≤ N)
      (hfBound : ∀ W : List (Fin 3), W.length ≤ k → lpNorm (orderedDerivative (W.map axis) f) 2 volume ≤ N)
      (W : List (Fin 3)) (hW : W.length ≤ k) :
      MemLp (orderedDerivative (W.map axis) G) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (W.map axis) G) 2 volume ≤ 3*K k*N := by
    have h := orderedDerivative_materialLogGradient_lpNorm a hR v t hf
      (fun W' hW' => ⟨(hV W' (hW'.trans hk)).1,hfBound W' hW'⟩) W hW
    refine ⟨h.1,h.2.trans ?_⟩
    have hPow : (2:ℝ)^W.length ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hW
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hPow (by positivity)) hN).trans ?_
    dsimp only [K]
    rw [pow_add (2:ℝ) ((k+2)^2) k]
    have ha : |a| ≤ 1+|a| := by linarith
    have hp : (0:ℝ) ≤ (max 1 (R⁻¹))^(k+2)*(2:ℝ)^((k+2)^2)*(2:ℝ)^k*N := by positivity
    calc
      _ = 3*|a| *((max 1 (R⁻¹))^(k+2)*(2:ℝ)^((k+2)^2)*(2:ℝ)^k*N) := by ring
      _ ≤ 3*(1+|a|)*((max 1 (R⁻¹))^(k+2)*(2:ℝ)^((k+2)^2)*(2:ℝ)^k*N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) hp
      _ = _ := by ring
  let X (x : Space) := ⟪e x,g₀ x⟫_ℝ
  let Y (x : Space) := ⟪H x,g₀ x⟫_ℝ
  let Z (x : Space) := ⟪f x,G x⟫_ℝ
  have hXₛ : ContDiff ℝ ∞ X := he.inner ℝ hg₀
  have hYₛ : ContDiff ℝ ∞ Y := hHₛ.inner ℝ hg₀
  have hZₛ : ContDiff ℝ ∞ Z := hf.inner ℝ hGₛ
  have hX := hHardy a hR he hDecay hNₑ hE J hJ
  have hY := orderedDerivative_boundedSmooth_product P.flip hg₀ hHₛ
    (norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hR) hH J hJ
  have hZ := hProduct f G hf hGₛ P hb hbm hV₀ (by positivity : 0 < 3*K b*V₀)
    (fun W hW => ⟨(hV W hW).1,(hGbd m le_rfl hV₁ (fun W' hW' => (hV W' hW').2) W hW).1,
      (hV W hW).2,(hGbd m le_rfl hV₁ (fun W' hW' => (hV W' hW').2) W hW).2⟩)
    (fun W hW => ⟨hVlow W hW,(hGbd b hbm hV₀.le hVlow W hW).2⟩) J hJ
  have hEq : (fun x => materialDerivative v (fun z => ⟪v z,g z⟫_ℝ) (t,x)) = X-Y+Z := by
    funext x
    have hRate := materialDerivative_weightDrift hO hv a hR (show (t,x) ∈ O from ⟨ht,mem_univ x⟩)
    change materialDerivative v (fun z => ⟪v z,g z⟫_ℝ) (t,x) = _ at hRate
    rw [hRate]
    change ⟪materialDerivative v v (t,x),g₀ x⟫_ℝ+Z x = X x-Y x+Z x
    rw [show materialDerivative v v (t,x) = e x-H x by dsimp only [e]; abel]
    rw [inner_sub_left] <;> rfl
  have hLin : D = orderedDerivative (J.map axis) X-orderedDerivative (J.map axis) Y+
      orderedDerivative (J.map axis) Z := by
    funext x
    change orderedDerivative (J.map axis) (fun y => materialDerivative v (fun z => ⟪v z,g z⟫_ℝ) (t,y)) x = _
    rw [hEq]
    change orderedDerivative (J.map axis) (fun y => X y-Y y+Z y) x = _
    rw [orderedDerivative_add isOpen_univ _ (hXₛ.sub hYₛ).contDiffOn hZₛ.contDiffOn (mem_univ x)]
    change orderedDerivative (J.map axis) (fun y => X y - Y y) x + orderedDerivative (J.map axis) Z x = _
    rw [orderedDerivative_sub isOpen_univ _ hXₛ.contDiffOn hYₛ.contDiffOn (mem_univ x)] <;> rfl
  rw [hLin]
  refine ⟨(hX.1.sub hY.1).add hZ.1,(lpNorm_add_le (hX.1.sub hY.1) (by norm_num)).trans ?_⟩
  refine (add_le_add (lpNorm_sub_le hX.1 (by norm_num)) (le_refl _)).trans ?_
  let S := (2:ℝ)^J.length
  have hX' : lpNorm (orderedDerivative (J.map axis) X) 2 volume ≤
      C*S*(K m*Nₑ) := by
    refine hX.2.trans ?_
    have hC : 3*A ≤ C := by
      dsimp only [C]
      linarith only [norm_nonneg P,show 0 ≤ 3*B*‖P‖ by positivity]
    calc
      _ = 3*A*S*(L m*Nₑ) := by dsimp only [L,S]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity))
        (mul_le_mul_of_nonneg_right (hL m) hNₑ) (by positivity) (by positivity)
  have hY' : lpNorm (orderedDerivative (J.map axis) Y) 2 volume ≤ C*S*(K m*Nₕ) := by
    refine hY.2.trans ?_
    have hC : ‖P.flip‖ ≤ C := by
      have hM : ‖P.flip‖ ≤ ‖P‖ := (ContinuousLinearMap.opNorm_flip P).le
      refine hM.trans ?_
      dsimp only [C]
      linarith only [hA.le,show 0 ≤ 3*B*‖P‖ by positivity]
    calc
      _ = ‖P.flip‖*S*(L m*Nₕ) := by dsimp only [L,S]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity))
        (mul_le_mul_of_nonneg_right (hL m) hNₕ) (by positivity) (by positivity)
  have hZ' : lpNorm (orderedDerivative (J.map axis) Z) 2 volume ≤
      C*S*((K b+K m)*(V₀*V₁)) := by
    refine hZ.2.trans ?_
    have hLowTerm := mul_nonneg (hK b).le (mul_nonneg hV₀.le hV₁)
    have hHighTerm := mul_nonneg (hK m).le (mul_nonneg hV₀.le hV₁)
    have hMax : max (V₁*(3*K b*V₀)) (V₀*(3*K m*V₁)) ≤ 3*((K b+K m)*(V₀*V₁)) := by
      apply max_le
      · calc
          _ = 3*(K b*(V₀*V₁)) := by ring
          _ ≤ _ := by rw [add_mul]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hHighTerm) (by norm_num)
      · calc
          _ = 3*(K m*(V₀*V₁)) := by ring
          _ ≤ _ := by rw [add_mul]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hLowTerm) (by norm_num)
    have hC : 3*B*‖P‖ ≤ C := by dsimp only [C]; linarith only [hA.le,norm_nonneg P]
    calc
      _ ≤ S*(B*‖P‖*(3*((K b+K m)*(V₀*V₁)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMax (by positivity)) (by positivity)
      _ = (3*B*‖P‖)*S*((K b+K m)*(V₀*V₁)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)
  exact (add_le_add (add_le_add hX' hY') hZ').trans_eq (by dsimp only [S]; ring)

end ChaplyginBlowup.Acoustic
