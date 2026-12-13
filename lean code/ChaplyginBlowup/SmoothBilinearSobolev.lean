import ChaplyginBlowup.WeakSobolevCommutatorSum
import ChaplyginBlowup.SmoothSpatialL2Jets

/-! The physical products of smooth background coefficients keep
only one high Sobolev norm. The Leibniz factors are measured with
the same weak spatial derivatives used in the inverse estimates. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup

open Acoustic

namespace Acoustic

theorem orderedDerivative_linearLp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] F) {f : Space → E} (hf : ContDiff ℝ ∞ f) (l : List Space)
    (hF : MemLp (orderedDerivative l f) 2 (volume : Measure Space)) :
    let D := orderedDerivative l (P ∘ f)
    MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ ‖P‖*lpNorm (orderedDerivative l f) 2 volume := by
  intro D
  have he : D = P ∘ orderedDerivative l f := funext fun x =>
    orderedDerivative_map isOpen_univ l P hf.contDiffOn (mem_univ x)
  rw [he]
  have h := lpNorm_mono_real (hF.norm.const_mul ‖P‖) (fun x => P.le_opNorm (orderedDerivative l f x))
  change lpNorm (P ∘ orderedDerivative l f) 2 volume ≤
    lpNorm (‖P‖ • fun x => ‖orderedDerivative l f x‖) 2 volume at h
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (norm_nonneg _),lpNorm_norm hF.1] at h
  exact ⟨P.comp_memLp' hF,h⟩

end Acoustic

variable {K L E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [CompleteSpace K] in
theorem spatialWordMaximum_le_of_smooth_rep {f : Space → K}
    (J : List Space → HilbertSpatialL2 K) {n k : ℕ} (hk : k ≤ n)
    (hRep : ∀ l : List Space, l.length ≤ n → (J l : Space → K) =ᵐ[volume] orderedDerivative l f)
    (hMem : ∀ I : List (Fin 3), I.length ≤ n →
      MemLp (orderedDerivative (I.map axis) f) 2 (volume : Measure Space))
    {N : ℝ} (hN : ∀ I : List (Fin 3), I.length = k →
      lpNorm (orderedDerivative (I.map axis) f) 2 volume ≤ N) :
    spatialWordMaximum J k ≤ N := by
  apply Finset.sup'_le
  intro I _
  let l := List.ofFn I
  have hl : l.length = k := List.length_ofFn
  have hl' : (l.map axis).length ≤ n := by simpa only [List.length_map,hl] using hk
  change ‖J (l.map axis)‖ ≤ N
  rw [Lp.norm_def,eLpNorm_congr_ae (hRep (l.map axis) hl'),
    toReal_eLpNorm (hMem l (hl.symm ▸ hk)).1]
  exact hN l hl

set_option maxHeartbeats 14000000 in
theorem exists_tame_smoothBilinear_wordLp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Space → K) (g : Space → L)
      (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (P : K →L[ℝ] L →L[ℝ] E) {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ {F₀ G₀ F₁ G₁ : ℝ}, 0 < F₀ → 0 < G₀ →
    (∀ I : List (Fin 3), I.length ≤ m →
      MemLp (orderedDerivative (I.map axis) f) 2 (volume : Measure Space) ∧
      MemLp (orderedDerivative (I.map axis) g) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative (I.map axis) f) 2 volume ≤ F₁ ∧
      lpNorm (orderedDerivative (I.map axis) g) 2 volume ≤ G₁) →
    (∀ I : List (Fin 3), I.length ≤ b →
      lpNorm (orderedDerivative (I.map axis) f) 2 volume ≤ F₀ ∧
      lpNorm (orderedDerivative (I.map axis) g) 2 volume ≤ G₀) →
    ∀ I : List (Fin 3), I.length ≤ m →
    let D := orderedDerivative (I.map axis) (fun x => P (f x) (g x))
    MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤ (2:ℝ)^I.length*(C*‖P‖*max (F₁*G₀) (F₀*G₁)) := by
  obtain ⟨C,hC,hTerms⟩ := exists_spatialWord_productBound_twoEndpoints (K := K) (L := L) (E := E)
  refine ⟨C,hC,?_⟩
  intro f g hf hg P b m hb hm F₀ G₀ F₁ G₁ hF₀ hG₀ hHigh hLow I hI D
  have hMemF (J : List (Fin 3)) (hJ : J.length ≤ m) := (hHigh J hJ).1
  have hMemG (J : List (Fin 3)) (hJ : J.length ≤ m) := (hHigh J hJ).2.1
  obtain ⟨F,hRepF,hDF⟩ := exists_smoothSpatialL2Jets hf m hMemF
  obtain ⟨G,hRepG,hDG⟩ := exists_smoothSpatialL2Jets hg m hMemG
  let a (l : List Space) := orderedDerivative l f
  have ha (l : List Space) : ContDiff ℝ ∞ (a l) :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hf.contDiffOn)
  let B := C*‖P‖*max (F₁*G₀) (F₀*G₁)
  let V (J : List (Fin 3) × List (Fin 3)) (x : Space) :=
    P (a (J.1.map axis) x) (orderedDerivative (J.2.map axis) g x)
  have hEq : D = ((derivativePartitions I).map V).sum := by
    funext x
    have h := orderedDerivative_clm_apply isOpen_univ (I.map axis) (P.contDiff.comp hf).contDiffOn
      hg.contDiffOn (mem_univ x)
    change D x = _ at h
    rw [h]
    simp only [derivativePartitions_map,List.map_map]
    let ev : (Space → E) →ₗ[ℝ] E := LinearMap.proj x
    change _ = ev (((derivativePartitions I).map V).sum)
    rw [map_list_sum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro J _
    exact congrArg (fun L₀ : L →L[ℝ] E => L₀ (orderedDerivative (J.2.map axis) g x))
      (orderedDerivative_map isOpen_univ (J.1.map axis) P hf.contDiffOn (mem_univ x))
  have hTerm (J : List (Fin 3) × List (Fin 3)) (hJ : J ∈ derivativePartitions I) :
      MemLp (V J) 2 (volume : Measure Space) ∧ lpNorm (V J) 2 volume ≤ B := by
    have hLen := derivativePartitions_length hJ
    have h := hTerms a F G ha (fun _ _ _ => rfl) (b := b) (mA := m) (mU := m) le_rfl hm
      (by omega : J.1.length ≤ m) (by omega : J.2.length ≤ m)
      (by intro; omega) (by intro; omega)
      hRepF hDF hDG hF₀ hG₀
      (fun k hk => spatialWordMaximum_le_of_smooth_rep F (hk.trans hm) hRepF hMemF
        (fun l hl => (hLow l (hl.symm ▸ hk)).1))
      (fun k hk => spatialWordMaximum_le_of_smooth_rep G (hk.trans hm) hRepG hMemG
        (fun l hl => (hLow l (hl.symm ▸ hk)).2))
      (fun k hk => spatialWordMaximum_le_of_smooth_rep F hk hRepF hMemF
        (fun l hl => (hHigh l (hl.symm ▸ hk)).2.2.1))
      (fun k hk => spatialWordMaximum_le_of_smooth_rep G hk hRepG hMemG
        (fun l hl => (hHigh l (hl.symm ▸ hk)).2.2.2))
      J.1.get J.2.get P
    let V' (x : Space) := P (a (J.1.map axis) x) (G (J.2.map axis) x)
    have hh : MemLp V' 2 (volume : Measure Space) ∧ lpNorm V' 2 volume ≤ B := by
      simpa only [V',B,List.ofFn_get] using h
    have hAE : V' =ᵐ[(volume : Measure Space)] V J :=
      (hRepG (J.2.map axis) (by simp only [List.length_map]; omega)).mono fun x hx =>
        congrArg (P (a (J.1.map axis) x)) hx
    have hMem := hh.1.ae_eq hAE
    have hNorm : lpNorm (V J) 2 volume = lpNorm V' 2 volume := by
      rw [← toReal_eLpNorm hMem.1,← toReal_eLpNorm hh.1.1,eLpNorm_congr_ae hAE]
    exact ⟨hMem,hNorm.trans_le hh.2⟩
  rw [hEq]
  obtain ⟨hMem,hNorm⟩ := lpNorm_list_sum_le_of_uniform (derivativePartitions I) V B hTerm
  simpa only [derivativePartitions_card,Nat.cast_pow,Nat.cast_ofNat,B] using And.intro hMem hNorm

end ChaplyginBlowup
