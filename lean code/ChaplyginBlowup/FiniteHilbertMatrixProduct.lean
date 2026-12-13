import ChaplyginBlowup.WeakMatrixProductLocal
import ChaplyginBlowup.HilbertOperatorEntries
import ChaplyginBlowup.SmoothBilinearSobolev
import ChaplyginBlowup.WeakSobolevCommutatorSum

/-! The two-endpoint Sobolev product estimate for the action of a physical
matrix on a real Hilbert-space-valued field, including the acoustic fibre. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem exists_positive_spatialWord_cap {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (Z : List Space → HilbertSpatialL2 F) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j ≤ m, spatialWordMaximum Z j ≤ K := by
  let M := ∑ j ∈ Finset.range (m+1), spatialWordMaximum Z j
  have hM : 0 ≤ M := Finset.sum_nonneg (fun j _ => spatialWordMaximum_nonneg Z j)
  refine ⟨M+1,by positivity,?_⟩
  intro j hj
  exact (Finset.single_le_sum (f := fun i => spatialWordMaximum Z i)
    (fun i _ => spatialWordMaximum_nonneg Z i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
    (le_add_of_nonneg_right zero_le_one)

set_option maxHeartbeats 4500000 in
/-- Construct the weak derivatives of the actual matrix action on the given
field, with a two-endpoint Sobolev bound on the product. Only finite
spatial square-integrability is used for the matrix entries. -/
theorem exists_hilbertMatrixProduct_slice_words_with_reps
    {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (basis : OrthonormalBasis ι ℝ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b m : ℕ}, 5 ≤ b → b ≤ m →
    ∀ (A : Space → K →L[ℝ] K), ContDiff ℝ ∞ A →
    ∀
      (X : List Space → HilbertSpatialL2 K), HasSpatialWeakDerivativesTo m X →
    let a := fun l => orderedDerivative l ((hilbertOperatorEntries basis) ∘ A)
    (∀ i : List (Fin 3), i.length ≤ m → MemLp (a (i.map axis)) 2 (volume : Measure Space)) →
    ∃ V : List Space → HilbertSpatialL2 K, HasSpatialWeakDerivativesTo m V ∧
      ((V [] : Space → K) =ᵐ[volume] fun x => A x (X [] x)) ∧
      (∀ i : List (Fin 3), i.length ≤ m →
        (V (i.map axis) : Space → K) =ᵐ[volume] matrixProductWord A X i) ∧
      ∀ {j : ℕ}, b ≤ j → j ≤ m → ∀ {N₀ N₁ F₀ F₁ : ℝ}, 0 < N₀ → 0 ≤ N₁ → 0 ≤ F₀ → 0 ≤ F₁ →
        (∀ i : List (Fin 3), i.length ≤ b → lpNorm (a (i.map axis)) 2 volume ≤ N₀) →
        (∀ i : List (Fin 3), i.length ≤ j → lpNorm (a (i.map axis)) 2 volume ≤ N₁) →
        (∀ k ≤ b, spatialWordMaximum X k ≤ F₀) → (∀ k ≤ j, spatialWordMaximum X k ≤ F₁) →
        ∀ i : List (Fin 3), i.length ≤ j → ‖V (i.map axis)‖ ≤
          (2:ℝ)^j*C*(N₁*F₀+N₀*F₁) := by
  obtain ⟨C,hC,hTame⟩ := exists_shiftedProduct_spatialWordSum_bound
    (K := EuclideanSpace ℝ (ι × ι)) (L := K) (E := K)
  let D := C*‖(hilbertMatrixAction basis)‖
  refine ⟨D+1,by dsimp only [D]; positivity,?_⟩
  intro b m hb hbm A hA X hX a hMem
  have hf := (hilbertOperatorEntries basis).contDiff.comp hA
  obtain ⟨J,hJ,hJd⟩ := exists_smoothSpatialL2Jets hf m hMem
  have hMax (n : ℕ) (hn : n ≤ m) (B : ℝ)
      (h : ∀ i : List (Fin 3), i.length ≤ n → lpNorm (a (i.map axis)) 2 volume ≤ B) :
      ∀ k ≤ n, spatialWordMaximum J k ≤ B := by
    intro k hk
    exact spatialWordMaximum_le_of_smooth_rep J (hk.trans hn) hJ hMem (fun I hI => h I (hI.symm ▸ hk))
  have hEq (i : List (Fin 3)) : matrixProductWord A X i =
      ((derivativePartitions i).map (fun p x => (hilbertMatrixAction basis)
        (a ((p.1++([] : List (Fin 3))).map axis) x) (X (p.2.map axis) x))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    funext x
    rw [List.append_nil]
    change orderedDerivative (p.1.map axis) A x _ = _
    rw [show a (p.1.map axis) x = (hilbertOperatorEntries basis) (orderedDerivative (p.1.map axis) A x) from
      orderedDerivative_map isOpen_univ _ (hilbertOperatorEntries basis) hA.contDiffOn (mem_univ x),
      hilbertMatrixAction_entries_apply]
  have hEst {j : ℕ} (hbj : b ≤ j) (hjm : j ≤ m) {N₀ N₁ F₀ F₁ : ℝ}
      (hN₀ : 0 < N₀) (hN₁ : 0 ≤ N₁) (hF₀ : 0 ≤ F₀) (hF₁ : 0 ≤ F₁)
      (hNlow : ∀ k ≤ b, spatialWordMaximum J k ≤ N₀)
      (hNhigh : ∀ k ≤ j, spatialWordMaximum J k ≤ N₁)
      (hFlow : ∀ k ≤ b, spatialWordMaximum X k ≤ F₀)
      (hFhigh : ∀ k ≤ j, spatialWordMaximum X k ≤ F₁)
      (i : List (Fin 3)) (hi : i.length ≤ j) :
      MemLp (matrixProductWord A X i) 2 (volume : Measure Space) ∧
      lpNorm (matrixProductWord A X i) 2 volume ≤ (2:ℝ)^j*(D+1)*(N₁*F₀+N₀*F₁) := by
    rw [hEq i]
    have h (ε : ℝ) (hε : 0 < ε) := hTame a J X
      (fun l => contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hf.contDiffOn))
      (fun _ _ _ => rfl) i [] b j j hb hbj le_rfl hi (by simp only [List.length_nil,add_zero]; omega)
      (by simpa only [List.length_nil,add_zero] using hi)
      (fun l hl => hJ l (hl.trans hjm)) (fun l hl e => hJd l (hl.trans_le hjm) e)
      (fun l hl e => hX l e (hl.trans_le hjm)) hN₀ (add_pos_of_nonneg_of_pos hF₀ hε)
      hNlow (fun k hk => (hFlow k hk).trans (le_add_of_nonneg_right hε.le)) hNhigh hFhigh (hilbertMatrixAction basis)
    refine ⟨(h 1 zero_lt_one).1,?_⟩
    have hLim : Tendsto (fun n : ℕ => (2:ℝ)^j*(D+1)*(N₁*(F₀+differenceStep n)+N₀*F₁))
        atTop (𝓝 ((2:ℝ)^j*(D+1)*(N₁*F₀+N₀*F₁))) := by
      have he : Tendsto differenceStep atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using ((((he.const_add F₀).const_mul N₁).add_const (N₀*F₁)).const_mul ((2:ℝ)^j*(D+1)))
    apply ge_of_tendsto' hLim
    intro n
    let ε := differenceStep n
    have hε := differenceStep_pos n
    apply (h ε hε).2.trans
    have hLo := mul_nonneg hN₁ (add_nonneg hF₀ hε.le)
    have hHi := mul_nonneg hN₀.le hF₁
    have hmax := max_le (le_add_of_nonneg_right hHi) (le_add_of_nonneg_left hLo)
    calc
      _ = (2:ℝ)^i.length*D*max (N₁*(F₀+ε)) (N₀*F₁) := by dsimp only [D]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num) hi)
        (le_add_of_nonneg_right zero_le_one) (by dsimp [D]; positivity) (by positivity))
        hmax (le_trans hLo (le_max_left _ _)) (by dsimp [D]; positivity)
  obtain ⟨K₀,hK₀,hK⟩ := exists_positive_spatialWord_cap J m
  obtain ⟨F₀,hF₀,hF⟩ := exists_positive_spatialWord_cap X m
  obtain ⟨V,hV,hVrep⟩ := exists_localMatrixProduct_weakJets A hA X hX (fun i hi =>
    (hEst hbm le_rfl hK₀ hK₀.le hF₀.le hF₀.le (fun k hk => hK k (hk.trans hbm)) hK
      (fun k hk => hF k (hk.trans hbm)) hF i hi).1)
  have hBase : (V [] : Space → K) =ᵐ[volume] fun x => A x (X [] x) := by
    simpa [matrixProductWord,derivativePartitions,orderedDerivative] using hVrep [] (Nat.zero_le _)
  refine ⟨V,hV,hBase,hVrep,?_⟩
  intro j hbj hjm N₀ N₁ F₀ F₁ hN₀ hN₁ hF₀ hF₁ hNlow hNhigh hFlow hFhigh i hi
  have h := hEst hbj hjm hN₀ hN₁ hF₀ hF₁ (hMax b hbm _ hNlow) (hMax j hjm _ hNhigh) hFlow hFhigh i hi
  rw [Lp.norm_def,eLpNorm_congr_ae (hVrep i (hi.trans hjm)),toReal_eLpNorm h.1.1]
  exact h.2

set_option maxHeartbeats 3300000 in
/-- The actual matrix product and its two-endpoint bound. -/
theorem exists_hilbertMatrixProduct_slice_words
    {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (basis : OrthonormalBasis ι ℝ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b m : ℕ}, 5 ≤ b → b ≤ m →
    ∀ (A : Space → K →L[ℝ] K), ContDiff ℝ ∞ A →
    ∀ (X : List Space → HilbertSpatialL2 K), HasSpatialWeakDerivativesTo m X →
    let a := fun l => orderedDerivative l ((hilbertOperatorEntries basis) ∘ A)
    (∀ i : List (Fin 3), i.length ≤ m → MemLp (a (i.map axis)) 2 (volume : Measure Space)) →
    ∃ V : List Space → HilbertSpatialL2 K, HasSpatialWeakDerivativesTo m V ∧
      ((V [] : Space → K) =ᵐ[volume] fun x => A x (X [] x)) ∧
      ∀ {j : ℕ}, b ≤ j → j ≤ m → ∀ {N₀ N₁ F₀ F₁ : ℝ}, 0 < N₀ → 0 ≤ N₁ → 0 ≤ F₀ → 0 ≤ F₁ →
        (∀ i : List (Fin 3), i.length ≤ b → lpNorm (a (i.map axis)) 2 volume ≤ N₀) →
        (∀ i : List (Fin 3), i.length ≤ j → lpNorm (a (i.map axis)) 2 volume ≤ N₁) →
        (∀ k ≤ b, spatialWordMaximum X k ≤ F₀) → (∀ k ≤ j, spatialWordMaximum X k ≤ F₁) →
        ∀ i : List (Fin 3), i.length ≤ j → ‖V (i.map axis)‖ ≤
          (2:ℝ)^j*C*(N₁*F₀+N₀*F₁) := by
  obtain ⟨C,hC,hProduct⟩ := exists_hilbertMatrixProduct_slice_words_with_reps basis
  refine ⟨C,hC,?_⟩
  intro b m hb hbm A hA X hX a hMem
  obtain ⟨V,hV,hBase,_,hBound⟩ := hProduct hb hbm A hA X hX hMem
  exact ⟨V,hV,hBase,hBound⟩

end ChaplyginBlowup.Acoustic
