import ChaplyginBlowup.ContinuousSobolevMultiplierBound
import ChaplyginBlowup.PositiveCoefficientPowers
import ChaplyginBlowup.SpatialCoefficientSupBound
import ChaplyginBlowup.PiolaCoefficientPerturbationJets

/-! Recover the sound variables appearing in the original equations.
The multiplier `c^p` preserves the continuous Sobolev trace and its
high background norm only multiplies the fixed low solution norm. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 14500000 in
theorem exists_soundPower_fixedDerivative_cap
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℝ E) (Afar P₀ : E →L[ℝ] E) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {P p : ℝ}, 2 ≤ P → |p| ≤ 3 → ∀ b : ℕ,
    ∀ (c : Space → ℝ), ContDiff ℝ ∞ c → (∀ x, c x ∈ Icc P⁻¹ P) →
    ∀ {N : ℝ}, 0 < N →
    (∀ j ≤ b+2, MemLp (iteratedFDeriv ℝ j (fun x => c x-1)) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j (fun x => c x-1)) 2 volume ≤ N) →
    let A (x : Space) := Afar+((c x)^p-1) • P₀
    ∀ J : List (Fin 3), J.length ≤ b → ∀ x,
      ‖orderedDerivative (J.map axis) A x‖ ≤
        ‖Afar‖+C*(P^(4*(b+3))*Real.exp (8*((b:ℝ)+3)^3)*N) := by
  let M := (ContinuousLinearMap.id ℝ ℝ).smulRight P₀
  let F := (hilbertOperatorEntries B).comp M
  let K := 1+‖F‖
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨C,hC,hSup⟩ := exists_hilbertOperator_fixedDerivative_cap B
  refine ⟨C*K,mul_pos hC hK,?_⟩
  intro P p hP hp b c hc hRange N hN hDer A J hJ x
  let g (x : Space) := (c x)^p-1
  let Z := P^(4*(b+3))*Real.exp (8*((b:ℝ)+3)^3)*N
  have hP₀ : 0 < P := zero_lt_two.trans_le hP
  have hg : ContDiff ℝ ∞ g := (hc.rpow_const_of_ne (fun x =>
    ((inv_pos.mpr hP₀).trans_le (hRange x).1).ne')).sub contDiff_const
  have hA : ContDiff ℝ ∞ A := contDiff_const.add (hg.smul contDiff_const)
  let f (x : Space) := hilbertOperatorEntries B (A x-Afar)
  have hf : f = F ∘ g := by
    funext x
    change hilbertOperatorEntries B (Afar+M (g x)-Afar) = hilbertOperatorEntries B (M (g x))
    rw [add_sub_cancel_left]
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hWords (I : List (Fin 3)) (hI : I.length ≤ b+2) :
      MemLp (Sobolev.coordinateJet f I) 2 (volume : Measure Space) ∧
        lpNorm (Sobolev.coordinateJet f I) 2 volume ≤ K*Z := by
    let w := orderedDerivative (I.map axis) g
    have hPower := Sobolev.lpNorm_positiveSound_power_coordinates hp hP hc hRange
      (m := b+2) (by omega) hN (fun j hj => (hDer j hj).1) (fun j hj => (hDer j hj).2) I hI
    have hw : MemLp w 2 (volume : Measure Space) ∧ lpNorm w 2 volume ≤ Z := by
      refine ⟨hPower.1,hPower.2.trans_eq ?_⟩
      dsimp only [Z]
      rw [show (((b+2:ℕ):ℝ)+1) = (b:ℝ)+3 by push_cast; ring]
    have hMap : Sobolev.coordinateJet f I = F ∘ w := by
      rw [hf]
      exact funext fun y => orderedDerivative_map isOpen_univ (I.map axis) F hg.contDiffOn (mem_univ y)
    rw [hMap]
    have hNorm := lpNorm_mono_real (hw.1.norm.const_mul K)
      (fun y => F.le_of_opNorm_le (le_add_of_nonneg_left zero_le_one) (w y))
    change lpNorm (F ∘ w) 2 volume ≤ lpNorm (K • fun y => ‖w y‖) 2 volume at hNorm
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hK.le,lpNorm_norm hw.1.1] at hNorm
    exact ⟨F.comp_memLp' hw.1,hNorm.trans (mul_le_mul_of_nonneg_left hw.2 hK.le)⟩
  have hStatic (I : List (Fin 3)) (_hI : I.length ≤ b) (y : Space) :
      ‖orderedDerivative (I.map axis) (fun _ : Space => Afar) y‖ ≤ ‖Afar‖ := by
    cases I with
    | nil => exact le_rfl
    | cons i l =>
      rw [orderedDerivative_const_nonempty Afar ((i::l).map axis) (by simp),Pi.zero_apply,norm_zero]
      exact norm_nonneg Afar
  have h := hSup (b := b) (S := ‖Afar‖) (mul_nonneg hK.le hZ)
    A (fun _ => Afar) hA contDiff_const hWords hStatic J hJ x
  exact h.trans_eq (by ring)

set_option maxHeartbeats 12000000 in
theorem exists_tame_soundPower_continuousSobolev_traceBound
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℝ E) (Afar P₀ : E →L[ℝ] E) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T P p : ℝ}, 2 ≤ P → |p| ≤ 3 → ∀ {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ (c : Icc (0:ℝ) T → Space → ℝ), (∀ t, ContDiff ℝ ∞ (c t)) →
    (∀ t x, c t x ∈ Icc P⁻¹ P) →
    ∀ (U W : List Space → Trace T (HilbertSpatialL2 E)),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) →
    let A (t : Icc (0:ℝ) T) (x : Space) := Afar+((c t x)^p-1) • P₀
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), W [] t x = A t x (U [] t x)) →
    ∀ (s : List Space → ℝ), (∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ s l) →
    ∀ {N₀ N₁ U₀ U₁ S : ℝ}, 0 < N₀ → 0 < N₁ → 0 ≤ U₀ → 0 ≤ U₁ → 0 ≤ S →
    (∀ I : List (Fin 3), I.length ≤ b → s (I.map axis) ≤ S) →
    (∀ t (I : List (Fin 3)), I.length ≤ m →
      MemLp (orderedDerivative (I.map axis) (fun x => c t x-1)) 2 (volume : Measure Space)) →
    (∀ t (I : List (Fin 3)), I.length ≤ b →
      lpNorm (orderedDerivative (I.map axis) (fun x => c t x-1)) 2 volume ≤ N₀) →
    (∀ t (I : List (Fin 3)), I.length ≤ m →
      lpNorm (orderedDerivative (I.map axis) (fun x => c t x-1)) 2 volume ≤ N₁) →
    (∀ t k, k ≤ b → spatialWordMaximum (fun l => U l t) k ≤ U₀) →
    (∀ t k, k ≤ m → spatialWordMaximum (fun l => U l t) k ≤ U₁) →
    let H (n : ℕ) := P^(4*(n+1))*Real.exp (8*((n:ℝ)+1)^3)*(3:ℝ)^n
    (∀ I : List (Fin 3), I.length ≤ b → ‖W (I.map axis)‖ ≤ (1+(2:ℝ)^b)*S*U₀) ∧
    ∀ I : List (Fin 3), I.length ≤ m →
      ‖W (I.map axis)‖ ≤ (1+(2:ℝ)^b)*S*U₀+S*U₁+
        (2:ℝ)^m*C*((H m*N₁)*U₀+(H b*N₀)*U₁) := by
  obtain ⟨C,hC,hTame⟩ := exists_tame_continuousSobolev_multiplierWord_bound B
  let M := (ContinuousLinearMap.id ℝ ℝ).smulRight P₀
  let F := (hilbertOperatorEntries B).comp M
  let J := 1+‖F‖
  have hJ : 0 < J := by dsimp only [J]; positivity
  refine ⟨C*J,mul_pos hC hJ,?_⟩
  intro T P p hP hp b m hb hbm c hc hRange U W hU hW A hRep s hs
    N₀ N₁ U₀ U₁ S hN₀ hN₁ hU₀ hU₁ hS hSup hMem hLow hHigh hUL hUH H
  let g (t : Icc (0:ℝ) T) (x : Space) := (c t x)^p-1
  have hP' : 0 < P := zero_lt_two.trans_le hP
  have hPower (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => (c t x)^p) :=
    (hc t).rpow_const_of_ne (fun x => ((inv_pos.mpr hP').trans_le (hRange t x).1).ne')
  have hg (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (g t) := (hPower t).sub contDiff_const
  have hA (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (A t) :=
    contDiff_const.add ((hg t).smul contDiff_const)
  have hPoint (t : Icc (0:ℝ) T) :
      (fun x => hilbertOperatorEntries B (A t x-Afar)) = F ∘ g t := by
    funext x
    change hilbertOperatorEntries B (Afar+M (g t x)-Afar) = hilbertOperatorEntries B (M (g t x))
    rw [add_sub_cancel_left]
  have hM (t : Icc (0:ℝ) T) (l : List Space) :
      orderedDerivative l (fun x => hilbertOperatorEntries B (A t x-Afar)) =
      F ∘ orderedDerivative l (g t) := by
    rw [hPoint t]
    exact funext fun x => orderedDerivative_map isOpen_univ l F (hg t).contDiffOn (mem_univ x)
  have hCoord (t : Icc (0:ℝ) T) {k : ℕ} (hk : 0 < k) (hkm : k ≤ m) {N : ℝ} (hN : 0 < N)
      (hB : ∀ I : List (Fin 3), I.length ≤ k →
        lpNorm (orderedDerivative (I.map axis) (fun x => c t x-1)) 2 volume ≤ N)
      (I : List (Fin 3)) (hI : I.length ≤ k) :
      MemLp (orderedDerivative (I.map axis) (g t)) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (I.map axis) (g t)) 2 volume ≤ H k*N := by
    have h := Sobolev.lpNorm_positivePower_coordinates_of_wordBound hp hP (hc t) (hRange t) hk hN
      (fun I hI => ⟨hMem t I (hI.trans hkm),hB I hI⟩) I hI
    exact ⟨h.1,h.2.trans_eq (by dsimp only [H]; ring)⟩
  have hb₀ : 0 < b := by omega
  have hm₀ : 0 < m := hb₀.trans_le hbm
  have hFbound (f : Space → ℝ) (hf : MemLp f 2 (volume : Measure Space)) :
      lpNorm (F ∘ f) 2 volume ≤ J*lpNorm f 2 volume := by
    have h := lpNorm_mono_real (hf.norm.const_mul J)
      (fun x => F.le_of_opNorm_le (le_add_of_nonneg_left zero_le_one) (f x))
    change lpNorm (F ∘ f) 2 volume ≤ lpNorm (J • fun x => ‖f x‖) 2 volume at h
    rwa [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hJ.le,lpNorm_norm hf.1] at h
  have hEntry (t : Icc (0:ℝ) T) (l : List Space) (hl : l.length ≤ m) :
      MemLp (orderedDerivative l (fun x => hilbertOperatorEntries B (A t x-Afar)))
        2 (volume : Measure Space) := by
    rw [hM t l]
    exact F.comp_memLp' (orderedDerivative_memLp_of_spatial_coordinates (hg t)
      (fun I hI => (hCoord t hm₀ le_rfl hN₁ (hHigh t) I hI).1) l hl)
  have hEntryBound (t : Icc (0:ℝ) T) {k : ℕ} (hk : 0 < k) (hkm : k ≤ m) {N : ℝ} (hN : 0 < N)
      (hB : ∀ I : List (Fin 3), I.length ≤ k →
        lpNorm (orderedDerivative (I.map axis) (fun x => c t x-1)) 2 volume ≤ N)
      (I : List (Fin 3)) (hI : I.length ≤ k) :
      lpNorm (orderedDerivative (I.map axis) (fun x => hilbertOperatorEntries B
        (A t x-Afar))) 2 volume ≤ J*(H k*N) := by
    rw [hM t (I.map axis)]
    have h := hCoord t hk hkm hN hB I hI
    exact (hFbound _ h.1).trans (mul_le_mul_of_nonneg_left h.2 hJ.le)
  have hH (n : ℕ) : 0 < H n := by dsimp only [H]; positivity
  obtain ⟨hL,hU'⟩ := hTame hb hbm A Afar hA s hs U W hU hW hRep hEntry
    (mul_pos hJ (mul_pos (hH b) hN₀)) (mul_pos hJ (mul_pos (hH m) hN₁)).le hU₀ hU₁ hS hSup
    (fun t => hEntryBound t hb₀ hbm hN₀ (hLow t))
    (fun t => hEntryBound t hm₀ le_rfl hN₁ (hHigh t)) hUL hUH
  exact ⟨hL,fun I hI => (hU' I hI).trans_eq (by ring)⟩

end ChaplyginBlowup.Acoustic
