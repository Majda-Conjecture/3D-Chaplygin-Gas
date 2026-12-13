import ChaplyginBlowup.SlabSobolevFromSlices
import ChaplyginBlowup.SpatialWeakProduct

/-! Adding physical Sobolev representatives in the equation for the corrected velocity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- Low and high bounds for one field with its actual weak spatial derivatives. -/
def HasSlabSobolevBounds {T : ℝ} (b m : ℕ) (f : TimeL2 T SpatialL2) (L H : ℝ) : Prop :=
  ∃ V : List Space → spaceFirstL2 T, V [] = slabSpatialSlices T f ∧
    HasSpatialWeakDerivativesTo m V ∧ labelTimeSobolevNorm V b ≤ L ∧ labelTimeSobolevNorm V m ≤ H

theorem HasSlabSobolevBounds.mono {T L H L' H' : ℝ} {b m : ℕ} {f : TimeL2 T SpatialL2}
    (h : HasSlabSobolevBounds b m f L H) (hl : L ≤ L') (hh : H ≤ H') :
    HasSlabSobolevBounds b m f L' H' := by
  obtain ⟨V,h₀,hV,hb,hm⟩ := h
  exact ⟨V,h₀,hV,hb.trans hl,hm.trans hh⟩

private theorem labelTimeSobolev_combine {T : ℝ} (m : ℕ) (U V W : List Space → spaceFirstL2 T)
    (h : ∀ l, ‖W l‖ ≤ ‖U l‖+‖V l‖) :
    labelTimeSobolevNorm W m ≤ (2:ℝ)^m*(labelTimeSobolevNorm U m+labelTimeSobolevNorm V m) := by
  apply labelTimeSobolevNorm_le_of_wordMaximum _ _ (add_nonneg
    (labelTimeSobolevNorm_nonneg _ _) (labelTimeSobolevNorm_nonneg _ _))
  intro k hk
  apply Finset.sup'_le
  intro w _
  exact (h _).trans (add_le_add ((norm_weakWord_le_maximum U w).trans (spatialWordMaximum_le_labelTimeSobolevNorm U hk))
    ((norm_weakWord_le_maximum V w).trans (spatialWordMaximum_le_labelTimeSobolevNorm V hk)))

theorem HasSlabSobolevBounds.add {T L₁ L₂ H₁ H₂ : ℝ} {b m : ℕ} {f g : TimeL2 T SpatialL2}
    (h₁ : HasSlabSobolevBounds b m f L₁ H₁) (h₂ : HasSlabSobolevBounds b m g L₂ H₂) :
    HasSlabSobolevBounds b m (f+g) ((2:ℝ)^b*(L₁+L₂)) ((2:ℝ)^m*(H₁+H₂)) := by
  obtain ⟨U,hU₀,hU,hu,hu'⟩ := h₁
  obtain ⟨V,hV₀,hV,hv,hv'⟩ := h₂
  let W (l : List Space) := U l+V l
  exact ⟨W,by dsimp only [W]; rw [hU₀,hV₀,map_add],fun l e hl => (hU l e hl).add (hV l e hl),
    (labelTimeSobolev_combine b U V W (fun l => norm_add_le _ _)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hu hv) (by positivity)),
    (labelTimeSobolev_combine m U V W (fun l => norm_add_le _ _)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hu' hv') (by positivity))⟩

theorem HasSlabSobolevBounds.sub {T L₁ L₂ H₁ H₂ : ℝ} {b m : ℕ} {f g : TimeL2 T SpatialL2}
    (h₁ : HasSlabSobolevBounds b m f L₁ H₁) (h₂ : HasSlabSobolevBounds b m g L₂ H₂) :
    HasSlabSobolevBounds b m (f-g) ((2:ℝ)^b*(L₁+L₂)) ((2:ℝ)^m*(H₁+H₂)) := by
  obtain ⟨U,hU₀,hU,hu,hu'⟩ := h₁
  obtain ⟨V,hV₀,hV,hv,hv'⟩ := h₂
  let W (l : List Space) := U l-V l
  exact ⟨W,by dsimp only [W]; rw [hU₀,hV₀,map_sub],fun l e hl => (hU l e hl).sub (hV l e hl),
    (labelTimeSobolev_combine b U V W (fun l => norm_sub_le _ _)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hu hv) (by positivity)),
    (labelTimeSobolev_combine m U V W (fun l => norm_sub_le _ _)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hu' hv') (by positivity))⟩

/-- Finite composition in the precise order of the corrected material equation. All
high coefficient terms multiply the original fixed-order input. -/
theorem correctedMaterial_combine_slab_bounds {T κ ω B L H : ℝ} {b m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : E →L[ℝ] TimeL2 T SpatialL2) (Q A W D : E →L[ℝ] E)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hB : 0 ≤ B) (hκ : 1 ≤ κ) (hω : κ ≤ ω)
    (h₂l : 2*(2:ℝ)^b ≤ κ) (h₂h : 2*(2:ℝ)^m ≤ ω)
    (hProj : ∀ (f : E) {l h : ℝ}, HasSlabSobolevBounds b m (N f) l h →
      HasSlabSobolevBounds b m (N (Q f)) (κ*l) ((ω/2)*(h+B*l)) ∧
      HasSlabSobolevBounds b m (N (f-Q f)) (κ*l) ((ω/2)*(h+B*l)))
    (hMat : ∀ (f : E) {l h : ℝ}, HasSlabSobolevBounds b m (N f) l h →
      ∀ M ∈ [A,W,D], HasSlabSobolevBounds b m (N (M f)) (κ*l) ((ω/2)*(h+B*l)))
    (g₀ g₁ z : E) (h₀ : HasSlabSobolevBounds b m (N g₀) L H)
    (h₁ : HasSlabSobolevBounds b m (N g₁) L H)
    (hz : HasSlabSobolevBounds b m (N z) L H) :
    let y := Q (g₀-A (g₁-Q g₁)-W (z+Q g₁))+(D z-Q (D z))
    HasSlabSobolevBounds b m (N y) (κ^6*L) (ω^6*(H+B*L)) := by
  intro y
  let S := H+B*L
  have hκ₀ : 0 ≤ κ := zero_le_one.trans hκ
  have hω₁ := hκ.trans hω
  have hS : 0 ≤ S := add_nonneg hH (mul_nonneg hB hL)
  let good (n : ℕ) (f : E) := HasSlabSobolevBounds b m (N f) (κ^n*L) (ω^n*S)
  have lift {n p : ℕ} (hn : n ≤ p) (f : E) (hf : good n f) : good p f :=
    hf.mono (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ hn) hL)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hω₁ hn) hS)
  have base (f : E) (hf : HasSlabSobolevBounds b m (N f) L H) : good 0 f := by
    simpa only [good,pow_zero,one_mul] using hf.mono le_rfl (le_add_of_nonneg_right (mul_nonneg hB hL))
  have step {n : ℕ} {f : E} (h : HasSlabSobolevBounds b m (N f) (κ*(κ^n*L))
      ((ω/2)*(ω^n*S+B*(κ^n*L)))) : good (n+1) f := by
    apply h.mono
    · exact le_of_eq (by rw [pow_succ]; ring)
    · have hBL : B*L ≤ S := le_add_of_nonneg_left hH
      have ha : B*(κ^n*L) ≤ ω^n*S := by
        rw [mul_left_comm]
        exact mul_le_mul (pow_le_pow_left₀ hκ₀ hω n) hBL (mul_nonneg hB hL) (by positivity)
      calc
        _ ≤ (ω/2)*(ω^n*S+ω^n*S) := mul_le_mul_of_nonneg_left (add_le_add le_rfl ha) (by positivity)
        _ = ω^(n+1)*S := by rw [pow_succ]; ring
  have proj {n : ℕ} {f : E} (hf : good n f) : good (n+1) (Q f) ∧ good (n+1) (f-Q f) := by
    obtain ⟨hl,hh⟩ := hProj f hf
    exact ⟨step hl,step hh⟩
  have mat {n : ℕ} {f : E} (hf : good n f) (M : E →L[ℝ] E) (hM : M ∈ [A,W,D]) :
      good (n+1) (M f) := step (hMat f hf M hM)
  have arith (K c F : ℝ) (hK : 0 ≤ K) (hF : 0 ≤ F) (hc : 2*c ≤ K) (n : ℕ) :
      c*(K^n*F+K^n*F) ≤ K^(n+1)*F := by
    calc
      _ = (2*c)*(K^n*F) := by ring
      _ ≤ K*(K^n*F) := mul_le_mul_of_nonneg_right hc (mul_nonneg (pow_nonneg hK _) hF)
      _ = _ := by rw [pow_succ]; ring
  have join {n : ℕ} {f g : E} (hf : good n f) (hg : good n g) : good (n+1) (f+g) ∧ good (n+1) (f-g) := by
    have hl := arith κ ((2:ℝ)^b) L hκ₀ hL h₂l n
    have hh := arith ω ((2:ℝ)^m) S (hκ₀.trans hω) hS h₂h n
    exact ⟨by simpa only [good,map_add] using (hf.add hg).mono hl hh,
      by simpa only [good,map_sub] using (hf.sub hg).mono hl hh⟩
  have hs₀ := base g₀ h₀
  have hs₁ := base g₁ h₁
  have hZ := base z hz
  have hg := proj hs₁
  have hAg := mat hg.2 A (by simp)
  have hZg := (join (lift (by decide : 0 ≤ 1) z hZ) hg.1).1
  have hW := mat hZg W (by simp)
  have hF₁ := (join (lift (by decide : 0 ≤ 2) g₀ hs₀) hAg).2
  have hF₂ := (join hF₁ hW).2
  have hD := (proj (mat hZ D (by simp))).2
  exact (join (proj hF₂).1 (lift (by decide : 2 ≤ 5) _ hD)).1

end ChaplyginBlowup.Acoustic
