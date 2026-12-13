import ChaplyginBlowup.SeedRayCoefficientGevrey
import ChaplyginBlowup.CompactSlabBoundedTraces
import ChaplyginBlowup.SeedNormalTransportCoefficients

/-! Recover the actual amplitude coefficient as a closed time path of
bounded spatial multipliers, retaining the one Mach factor from the
base velocity gradient. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace Topology

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "Fibre" => AcousticFibre
local notation "Op" => (Space →L[ℝ] Space)
local notation "Mᵇ" => (Space →ᵇ (Fibre →L[ℝ] Fibre))
local notation "Cᵇ" => (Space →ᵇ Fibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 22000000 in
set_option synthInstance.maxSize 256 in
theorem exists_seedAmplitude_coefficientTraces {L M R P : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hR : 0 < R) (hP : 1 ≤ P) :
    ∃ C Q : ℝ, 0 < C ∧ 0 < Q ∧ ∀ {T μ : ℝ} (hT : 0 < T), 0 ≤ μ →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      ∀ (Z : Word → Trace T Cᵇ) (v m : SpaceTime → Space),
        (∀ (t : I) x, v (t,x) = (Z [] t x).snd) →
        (∀ l t x, HasFDerivAt (Z l t : Space → Fibre)
          (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
        (∀ t : I, SpatialGevreySup (Z [] t : Space → Fibre) (L*μ) R) →
        ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S →
        (∀ t : I, SpatialGevreySup (fun x => m (t,x)) M R) →
        (∀ z ∈ S, ‖m z‖^2 ∈ Icc P⁻¹ P) →
        ∀ {K : Set Space}, IsCompact K → (∀ t ∈ I, ∀ x ∉ K, v (t,x) = 0) →
        ∃ (A : Fin 3 → List Space → Trace T Mᵇ) (B : List Space → Trace T Mᵇ),
          (∀ i t, ContDiff ℝ ∞ (A i [] t : Space → Fibre →L[ℝ] Fibre)) ∧
          (∀ t, ContDiff ℝ ∞ (B [] t : Space → Fibre →L[ℝ] Fibre)) ∧
          (∀ i l t x, A i l t x = orderedDerivative l (A i [] t) x) ∧
          (∀ l t x, B l t x = orderedDerivative l (B [] t) x) ∧
          (∀ i (t : I) x u, A i [] t x u = -(v (t,x) i) • u) ∧
          (∀ i t x u u', ⟪u,A i [] t x u'⟫_ℝ = ⟪A i [] t x u,u'⟫_ℝ) ∧
          (∀ (t : I) x u, B [] t x u =
            seedVectorStateEmbedding (Ray.amplitudeRhs (velocityJacobian v (t,x)) (m (t,x)) u.snd)) ∧
          (∀ i (l : Word) t, ‖A i (l.map axis) t‖ ≤ (C*μ)*Q^l.length*(l.length.factorial:ℝ)^2) ∧
          (∀ (l : Word) t, ‖B (l.map axis) t‖ ≤ (C*μ)*Q^l.length*(l.length.factorial:ℝ)^2) := by
  let π := WithLp.sndL 2 ℝ ℝ Space
  let H := (compL ℝ Fibre Space Fibre (seedVectorStateEmbedding)).comp
    ((compL ℝ Fibre Space Space).flip π)
  let Cj := 12*R*(‖π‖*L)
  obtain ⟨C₀,Q₀,hC₀,hQ₀,hRay⟩ := exists_seedRayAmplitudeCoefficient_spatialGevrey
    hM (show 0 < 4*R by positivity) hP
  let C := 1+(∑ i : Fin 3, ‖seedTransportPrincipal i‖)*L+‖H‖*C₀*Cj
  let Q := max R Q₀
  have hC : 0 < C := by dsimp only [C,Cj]; positivity
  have hQ : 0 < Q := hR.trans_le (le_max_left _ _)
  refine ⟨C,Q,hC,hQ,?_⟩
  intro T μ hT hμ I S Z v m hvZ hZ hZG hv hm hMS hRange K hK hVoff
  let J := velocityJacobian v
  have hJ : ContDiffOn ℝ ∞ J S := by
    refine ((hv.fderivWithin ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
      (m := ∞) (by simp)).clm_comp (contDiffOn_const (c := inr ℝ ℝ Space))).congr ?_
    intro z hz
    exact fderiv_spaceSlice (hv.differentiableOn (by simp)) hz.1 z.2
  have hM₀ (z : SpaceTime) (hz : z ∈ S) : m z ≠ 0 := by
    intro h
    have hp := (hRange z hz).1
    rw [h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hp
    exact (not_le_of_gt (inv_pos.mpr (zero_lt_one.trans_le hP))) hp
  let F (z : SpaceTime) := H (rayAmplitudeCoefficient (J z) (m z))
  have hInv : ContDiffOn ℝ ∞ (fun z => (‖m z‖^2)⁻¹) S := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (hm.inner ℝ hm).inv (fun z hz => by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hM₀ z hz)))
  have hPS : ContDiffOn ℝ ∞ (phaseLongitudinal ∘ m) S := by
    have hSpan := (toSpanSingletonCLE (𝕜 := ℝ) (E := Space)).contDiff.comp_contDiffOn hm
    have hInner := (innerSL ℝ (E := Space)).contDiff.comp_contDiffOn hm
    exact hInv.smul (hSpan.clm_comp hInner)
  have hF : ContDiffOn ℝ ∞ F S :=
    H.contDiff.comp_contDiffOn (((hPS.clm_comp hJ).const_smul (2:ℝ)).sub hJ)
  have hFK (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ K) : F (t,x) = 0 := by
    have he : (fun y => v (t,y)) =ᶠ[𝓝 x] (fun _ => (0:Space)) :=
      Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds (show x ∈ Kᶜ from hx))
        (fun y hy => hVoff t ht y hy)
    change H (rayAmplitudeCoefficient (fderiv ℝ (fun y => v (t,y)) x) (m (t,x))) = 0
    have hzero : fderiv ℝ (fun _ : Space => (0:Space)) x = 0 := by simp
    rw [he.fderiv_eq (𝕜 := ℝ),hzero,rayAmplitudeCoefficient,comp_zero]
    change H ((2:ℝ) • (0:Op)-(0:Op)) = 0
    simp
  obtain ⟨B,hB⟩ := exists_compactSlab_orderedBoundedTraces hT hK hF hFK
  obtain ⟨A,_,hAs,_,hAj,_,hAv,hSym,_,hAN,_⟩ := exists_seedNormalTransport_coefficientTraces Z hZ
  have hZA (t : I) : ContDiff ℝ ∞ (Z [] t : Space → Fibre) :=
    soundSpatialJets_contDiff _ (fun l x => hZ l t x) []
  have hBV (t : I) : (B [] t : Space → Fibre →L[ℝ] Fibre) = fun x => F (t,x) := funext (hB [] t)
  have hBf (t : I) : ContDiff ℝ ∞ (fun x => F (t,x)) :=
    contDiffOn_univ.mp (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  refine ⟨A,B,hAs,fun t => by rw [hBV]; exact hBf t,hAj,?_,?_,hSym,?_,?_,?_⟩
  · intro l t x
    rw [hBV]
    exact hB l t x
  · intro i t x u
    rw [hAv, hvZ]
  · intro t x u
    rw [hB [] t x]
    change seedVectorStateEmbedding (rayAmplitudeCoefficient (J (t,x)) (m (t,x)) u.snd) = _
    rw [rayAmplitudeCoefficient_apply]
  · intro i l t
    have hZ₀ : ‖Z l t‖ ≤ (L*μ)*R^l.length*(l.length.factorial:ℝ)^2 := by
      apply (BoundedContinuousFunction.norm_le (by positivity)).2
      intro x
      rw [congrFun (soundSpatialJets_eq_orderedDerivative _ (fun j y => hZ j t y) l) x]
      exact hZG t l x
    have hLead : ‖seedTransportPrincipal i‖*L ≤ C := by
      have h := mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (fun j (_ : j ∈ Finset.univ) => norm_nonneg (seedTransportPrincipal j))
        (Finset.mem_univ i)) hL.le
      dsimp only [C]
      linarith only [h,show 0 ≤ ‖H‖*C₀*Cj by dsimp only [Cj]; positivity]
    refine (hAN i l t).trans ((mul_le_mul_of_nonneg_left hZ₀ (norm_nonneg (seedTransportPrincipal i))).trans ?_)
    calc
      _ = ((‖seedTransportPrincipal i‖*L)*μ)*R^l.length*(l.length.factorial:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hLead hμ) (pow_le_pow_left₀ hR.le (le_max_left _ _) _)
          (pow_nonneg hR.le _) (mul_nonneg hC.le hμ)) (sq_nonneg _)
  · intro l t
    have hVeq : (fun x => v (t,x)) = π ∘ (Z [] t : Space → Fibre) := funext (hvZ t)
    have hVs : ContDiff ℝ ∞ (fun x => v (t,x)) := hVeq ▸ π.contDiff.comp (hZA t)
    have hVG : SpatialGevreySup (fun x => v (t,x)) (‖π‖*(L*μ)) R :=
      hVeq ▸ (hZG t).postcomp (hZA t) π
    have hJC : SpatialGevreySup (fun x => J (t,x)) (Cj*μ) (4*R) := by
      have h := hVG.of_fderiv hVs (by positivity) hR.le
      have hScale : 12*R*(‖π‖*(L*μ)) = Cj*μ := by dsimp only [Cj]; ring
      rw [show (fun x => J (t,x)) = fderiv ℝ (fun x => v (t,x)) from rfl,← hScale]
      exact h
    have hJs : ContDiff ℝ ∞ (fun x => J (t,x)) := hVs.fderiv_right (m := ∞) (by simp)
    have hMs : ContDiff ℝ ∞ (fun x => m (t,x)) :=
      contDiffOn_univ.mp (hm.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨t.property,mem_univ x⟩))
    have hMU := spatialGevreySup_mono hM hR.le le_rfl (show R ≤ 4*R by linarith [hR.le]) (hMS t)
    have hL := hRay (by dsimp only [Cj]; positivity) hMs hJs hMU hJC
      (fun x => hRange (t,x) ⟨t.property,mem_univ x⟩)
    have hSS : ContDiff ℝ ∞ (fun x => rayAmplitudeCoefficient (J (t,x)) (m (t,x))) := by
      have hc := (hPS.clm_comp hJ).const_smul (2:ℝ) |>.sub hJ
      exact contDiffOn_univ.mp (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨t.property,mem_univ x⟩))
    have hFS : SpatialGevreySup (fun x => F (t,x)) (C*μ) Q := by
      refine spatialGevreySup_mono (by positivity) hQ₀.le ?_ (le_max_right _ _) (hL.postcomp hSS H)
      have hCj : ‖H‖*C₀*Cj ≤ C := by
        dsimp only [C]
        exact le_add_of_nonneg_left (by positivity)
      calc
        _ = (‖H‖*C₀*Cj)*μ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCj hμ
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro x
    rw [hB]
    exact hFS l x

end ChaplyginBlowup.Seed
