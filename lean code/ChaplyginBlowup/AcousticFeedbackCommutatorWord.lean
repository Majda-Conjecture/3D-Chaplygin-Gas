import ChaplyginBlowup.AcousticFixedFeedback

/-! The pointwise coefficient commutator allows the actual highest
coefficient derivatives to be used in spatial L². -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- The ordered product terms with at least one derivative on the
feedback coefficient, including the multiplicities of the word. -/
def acousticFeedbackCommutatorWord (Q : Space → AcousticFibre →L[ℝ] AcousticFibre)
    (U : List Space → EnergySpace) (w : List (Fin 3)) : Space → AcousticFibre :=
  ((commutatorPartitions w).map fun p x =>
    orderedDerivative (p.1.map axis) Q x (U (p.2.map axis) x)).sum

set_option maxHeartbeats 9500000 in
theorem acousticFeedbackCommutatorWord_add
    {Q₀ Q₁ : Space → AcousticFibre →L[ℝ] AcousticFibre}
    (h₀ : ContDiff ℝ ∞ Q₀) (h₁ : ContDiff ℝ ∞ Q₁)
    (U : List Space → EnergySpace) (w : List (Fin 3)) :
    acousticFeedbackCommutatorWord (Q₀+Q₁) U w =
      acousticFeedbackCommutatorWord Q₀ U w+acousticFeedbackCommutatorWord Q₁ U w := by
  unfold acousticFeedbackCommutatorWord
  rw [← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  funext x
  change orderedDerivative (p.1.map axis) (fun z => Q₀ z+Q₁ z) x (U (p.2.map axis) x) = _
  rw [orderedDerivative_add isOpen_univ _ h₀.contDiffOn h₁.contDiffOn (mem_univ x)]
  rfl

set_option maxHeartbeats 8500000 in
theorem acousticFeedbackCommutatorWord_ae_of_multiplier
    (Q : Space → AcousticFibre →L[ℝ] AcousticFibre)
    (N : List Space → EnergySpace →L[ℝ] EnergySpace)
    (U : List Space → EnergySpace) (w : List (Fin 3))
    (hN : ∀ l, l.length ≤ w.length → ∀ u : EnergySpace,
      (N l u : Space → AcousticFibre) =ᵐ[volume] fun x => orderedDerivative l Q x (u x)) :
    (spatialWeakCommutator N U (w.map axis) : Space → AcousticFibre) =ᵐ[volume]
      acousticFeedbackCommutatorWord Q U w := by
  unfold spatialWeakCommutator acousticFeedbackCommutatorWord
  rw [commutatorPartitions_map,List.map_map]
  apply spatialL2_coe_listSum
  intro p hp
  have hLen := derivativePartitions_length (List.mem_filter.mp hp).1
  exact hN _ (by simp only [List.length_map]; omega) _

set_option maxHeartbeats 19000000 in
/-- Bound the actual finite commutator in spatial L². The perturbation
uses only spatial L² coefficient derivatives, while the fixed weight is
estimated by its own bounded derivatives. -/
theorem exists_tame_acousticFeedbackCommutatorWord_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (w : List (Fin 3)) (b : ℕ), let m := w.length
      4 ≤ b → b < m →
    ∀ {Q Q₀ : Space → AcousticFibre →L[ℝ] AcousticFibre},
      ContDiff ℝ ∞ Q → ContDiff ℝ ∞ Q₀ →
    ∀ U : List Space → EnergySpace, HasSpatialWeakDerivativesTo (m-1) U →
    let A (l : List Space) := orderedDerivative l
      (fun x => hilbertOperatorEntries basis (Q x-Q₀ x))
    (∀ l, l.length ≤ m → MemLp (A l) 2 (volume : Measure Space)) →
    ∀ {B₀ B₁ U₀ U₁ D : ℝ}, 0 < B₀ → 0 < U₀ → 0 ≤ D →
    (∀ l : List (Fin 3), l.length ≤ b → lpNorm (A (l.map axis)) 2 volume ≤ B₀) →
    (∀ l : List (Fin 3), l.length ≤ m → lpNorm (A (l.map axis)) 2 volume ≤ B₁) →
    (∀ j ≤ b, spatialWordMaximum U j ≤ U₀) →
    (∀ j ≤ m-1, spatialWordMaximum U j ≤ U₁) →
    (∀ l : List (Fin 3), l ≠ [] → l.length ≤ m → ∀ x, ‖orderedDerivative (l.map axis) Q₀ x‖ ≤ D) →
    let S := acousticFeedbackCommutatorWord Q U w
    MemLp S 2 (volume : Measure Space) ∧
      lpNorm S 2 volume ≤ (2:ℝ)^m*C*max (B₁*U₀) (B₀*U₁)+(2:ℝ)^m*D*U₁ := by
  obtain ⟨K,hK,hBound⟩ := exists_multiplierCommutator_wordSum_bound
    (K := EuclideanSpace ℝ (ι × ι)) (L := AcousticFibre) (E := AcousticFibre)
  let J := hilbertMatrixAction basis
  have hJ : 0 ≤ ‖J‖ := J.opNorm_nonneg
  refine ⟨K*(‖J‖+1),mul_pos hK (add_pos_of_nonneg_of_pos hJ zero_lt_one),?_⟩
  intro w b m hb hbm Q Q₀ hQ hQ₀ U hU A hMem B₀ B₁ U₀ U₁ D hB₀ hU₀ hD hLow hHigh huLow huHigh hFixed S
  let Q₁ := Q-Q₀
  have hQ₁ : ContDiff ℝ ∞ Q₁ := hQ.sub hQ₀
  let f (x : Space) := hilbertOperatorEntries basis (Q₁ x)
  have hf : ContDiff ℝ ∞ f := (hilbertOperatorEntries basis).contDiff.comp hQ₁
  obtain ⟨L,hL,hRep⟩ := exists_weakSpatialJets_of_smooth hf m hMem
  have hA (l : List Space) : ContDiff ℝ ∞ (A l) :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hf.contDiffOn)
  have hMax (j : ℕ) (hj : j ≤ m) {N : ℝ}
      (h : ∀ l : List (Fin 3), l.length = j → lpNorm (A (l.map axis)) 2 volume ≤ N) :
      spatialWordMaximum L j ≤ N := by
    apply Finset.sup'_le
    intro i _
    let l := (List.ofFn i).map axis
    have hl : l.length ≤ m := by simpa only [l,List.length_map,List.length_ofFn] using hj
    change ‖L l‖ ≤ N
    have hd : MemLp (orderedDerivative l f) 2 (volume : Measure Space) := hMem l hl
    rw [Lp.norm_def,eLpNorm_congr_ae (hRep l hl),toReal_eLpNorm hd.1]
    exact h (List.ofFn i) List.length_ofFn
  have hDyn := hBound A L U hA (fun _ _ _ => rfl) w b hb hbm hRep
    (fun l hl e => hL l e hl) (fun l hl e => hU l e hl) hB₀ hU₀
    (fun j hj => hMax j (hj.trans hbm.le) (fun l hl => hLow l (hl.symm ▸ hj))) huLow
    (fun j hj => hMax j hj (fun l hl => hHigh l (hl.symm ▸ hj))) huHigh J
  have hDynRep : acousticFeedbackCommutatorWord Q₁ U w =
      ((commutatorPartitions w).map fun p x => J (A (p.1.map axis) x) (U (p.2.map axis) x)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    funext x
    have he := orderedDerivative_hilbertOperatorEntries_on basis isOpen_univ (p.1.map axis)
      hQ₁.contDiffOn (mem_univ x)
    change A (p.1.map axis) x = hilbertOperatorEntries basis (orderedDerivative (p.1.map axis) Q₁ x) at he
    change orderedDerivative (p.1.map axis) Q₁ x (U (p.2.map axis) x) =
      J (A (p.1.map axis) x) (U (p.2.map axis) x)
    rw [he,hilbertMatrixAction_entries_apply]
  let F (p : List (Fin 3) × List (Fin 3)) (x : Space) :=
    orderedDerivative (p.1.map axis) Q₀ x (U (p.2.map axis) x)
  have hU₁ : 0 ≤ U₁ := (spatialWordMaximum_nonneg U 0).trans (huHigh 0 (Nat.zero_le _))
  have hPt (p : List (Fin 3) × List (Fin 3)) (hp : p ∈ commutatorPartitions w) :
      MemLp (F p) 2 (volume : Measure Space) ∧ lpNorm (F p) 2 volume ≤ D*U₁ := by
    have hLen := derivativePartitions_length (List.mem_filter.mp hp).1
    have hLt := commutatorPartitions_right_length hp
    have he : p.1 ≠ [] := by
      intro hn
      have h := (List.mem_filter.mp hp).2
      simp [hn] at h
    let l := p.1.map axis
    let d := orderedDerivative l Q₀
    have hd : MemLp d ∞ (volume : Measure Space) := memLp_top_of_bound
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hQ₀.contDiffOn)).continuous.aestronglyMeasurable
      D (Eventually.of_forall (hFixed p.1 he (by omega)))
    let Y := spatialCoefficientL2 hd (U (p.2.map axis))
    have hY : (Y : Space → AcousticFibre) =ᵐ[volume] F p := spatialCoefficientL2_ae hd _
    have hLp := (Lp.memLp Y).ae_eq hY
    have hu := norm_weakWord_le_maximum U p.2.get
    rw [List.ofFn_get] at hu
    have hNorm : ‖Y‖ ≤ D*U₁ :=
      ((spatialCoefficientL2 hd).le_of_opNorm_le
        (spatialCoefficientL2_norm_le hd hD (Eventually.of_forall (hFixed p.1 he (by omega)))) _).trans
        (mul_le_mul_of_nonneg_left (hu.trans (huHigh _ (Nat.le_sub_one_of_lt hLt))) hD)
    refine ⟨hLp,?_⟩
    rwa [Lp.norm_def,eLpNorm_congr_ae hY,toReal_eLpNorm hLp.1] at hNorm
  have hFix := lpNorm_list_sum_le_of_uniform (commutatorPartitions w) F (D*U₁) hPt
  have hCount : ((commutatorPartitions w).length:ℝ) ≤ (2:ℝ)^m := by
    exact_mod_cast (show (commutatorPartitions w).length ≤ 2^w.length by
      rw [← derivativePartitions_card w]
      exact List.length_filter_le ..)
  have hSplit : S = acousticFeedbackCommutatorWord Q₁ U w+acousticFeedbackCommutatorWord Q₀ U w := by
    have hs : Q₁+Q₀ = Q := by dsimp only [Q₁]; exact sub_add_cancel Q Q₀
    change acousticFeedbackCommutatorWord Q U w = _
    rw [← hs]
    exact acousticFeedbackCommutatorWord_add hQ₁ hQ₀ U w
  rw [hSplit,hDynRep]
  change MemLp (_+((commutatorPartitions w).map F).sum) 2 (volume : Measure Space) ∧ _
  refine ⟨hDyn.1.add hFix.1,(lpNorm_add_le hDyn.1 (by norm_num)).trans ?_⟩
  have hB₁ : 0 ≤ B₁ := lpNorm_nonneg.trans (hHigh [] (Nat.zero_le _))
  have hScale : 0 ≤ max (B₁*U₀) (B₀*U₁) := (mul_nonneg hB₁ hU₀.le).trans (le_max_left ..)
  refine add_le_add (hDyn.2.trans ?_) (hFix.2.trans ?_)
  · calc
      _ ≤ (2:ℝ)^m*((K*(‖J‖+1))*max (B₁*U₀) (B₀*U₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hK.le) hScale) (by positivity)
      _ = _ := by ring
  · exact (mul_le_mul_of_nonneg_right hCount (mul_nonneg hD hU₁)).trans_eq (mul_assoc _ _ _).symm

end ChaplyginBlowup.Acoustic
