import ChaplyginBlowup.WeakSobolevWordSupremum

/-! A lower-order term of the differentiated principal operator uses
at most (m - 1) derivatives of the unknown. The coefficient can use
order (m + 1), and only one factor uses its high norm. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal ContDiff

namespace ChaplyginBlowup

open Acoustic Newtonian

variable {K L E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem spatialWord_cons {n : ℕ} (i : Fin 3) (w : Fin n → Fin 3) :
    (List.ofFn (Fin.cons i w)).map axis = axis i::(List.ofFn w).map axis := by
  rw [List.ofFn_succ,List.map_cons,Fin.cons_zero]
  simp only [Fin.cons_succ]

set_option maxHeartbeats 10500000 in
theorem exists_spatialWord_productBound_twoEndpoints :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a : List Space → Space → K) (A : List Space → HilbertSpatialL2 K)
      (U : List Space → HilbertSpatialL2 L),
      (∀ l, ContDiff ℝ ∞ (a l)) →
      (∀ l (i : Fin 3) x, fderiv ℝ (a l) x (axis i) = a (axis i::l) x) →
      ∀ {b mA mU r s : ℕ}, mU ≤ mA → b ≤ mU → r ≤ mA → s ≤ mU →
      (r+2 ≤ mU → r+2+s ≤ mU+b) → (¬r+2 ≤ mU → s+2 ≤ b) →
      (∀ l : List Space, l.length ≤ mA → (A l : Space → K) =ᵐ[volume] a l) →
      (∀ l : List Space, l.length < mA → ∀ e, IsSpatialWeakDerivative e (A l) (A (e::l))) →
      (∀ l : List Space, l.length < mU → ∀ e, IsSpatialWeakDerivative e (U l) (U (e::l))) →
      ∀ {A₀ U₀ A₁ U₁ : ℝ}, 0 < A₀ → 0 < U₀ →
      (∀ k ≤ b, spatialWordMaximum A k ≤ A₀) → (∀ k ≤ b, spatialWordMaximum U k ≤ U₀) →
      (∀ k ≤ mA, spatialWordMaximum A k ≤ A₁) → (∀ k ≤ mU, spatialWordMaximum U k ≤ U₁) →
      ∀ (I : Fin r → Fin 3) (J : Fin s → Fin 3) (P : K →L[ℝ] L →L[ℝ] E),
      let i := (List.ofFn I).map axis
      let j := (List.ofFn J).map axis
      let F (x : Space) := P (a i x) (U j x)
      MemLp F 2 (volume : Measure Space) ∧ lpNorm F 2 volume ≤ C*‖P‖*max (A₁*U₀) (A₀*U₁) := by
  obtain ⟨C,hC,hProduct⟩ := exists_tame_spatialWord_productBound (K := K) (L := L) (E := E)
  obtain ⟨D,hD,hSup⟩ := exists_weakHilbert_wordEssSupBound (K := L)
  let M := max C (12*D)
  have hM : 0 < M := hC.trans_le (le_max_left ..)
  refine ⟨M,hM,?_⟩
  intro a A U ha hDiff b mA mU r s hOrders hBaseline hrm hsm hFirst hLast
    hRep hA hU A₀ U₀ A₁ U₁ hA₀ hU₀ hAlow hUlow hAhigh hUhigh I J P i j F
  have hA₁ : 0 ≤ A₁ := (spatialWordMaximum_nonneg A 0).trans (hAhigh 0 (Nat.zero_le _))
  have hBudget : 0 ≤ max (A₁*U₀) (A₀*U₁) := (mul_nonneg hA₁ hU₀.le).trans (le_max_left ..)
  by_cases hl : r+2 ≤ mU
  · obtain ⟨hf,hfNorm⟩ := hProduct a A U ha hDiff (b := b) (m := mU) hl hsm (hFirst hl)
      (fun l hh => hRep l (hh.trans hOrders)) (fun l hh => hA l (hh.trans_le hOrders)) hU
      hA₀ hU₀ hAlow hUlow (fun k hk => hAhigh k (hk.trans hOrders)) hUhigh I J P
    exact ⟨hf,hfNorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) P.opNorm_nonneg) hBudget)⟩
  have hjb : j.length+2 ≤ b := by
    simpa [j] using hLast hl
  have hWeak : ∀ l : List Space, l.length < b → ∀ e, IsSpatialWeakDerivative e (U l) (U (e::l)) :=
    fun l hl => hU l (hl.trans_le hBaseline)
  obtain ⟨hSupAE,_⟩ := hSup U b hWeak j hjb
  have Uword {k : ℕ} (w : Fin k → Fin 3) (hw : k ≤ b) :
      ‖U ((List.ofFn w).map axis)‖ ≤ U₀ :=
    (norm_weakWord_le_maximum U w).trans (hUlow k hw)
  have hsb : s+2 ≤ b := by simpa only [j,List.length_map,List.length_ofFn] using hjb
  have hSup₀ : ∀ᵐ x ∂(volume : Measure Space), ‖U j x‖ ≤ 12*D*U₀ := by
    filter_upwards [hSupAE] with x hx
    refine hx.trans ?_
    calc
      _ ≤ D*∑ _i : Fin 3, 4*U₀ := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        apply Finset.sum_le_sum
        intro k _
        have h₀ : ‖U j‖ ≤ U₀ := Uword J (by omega)
        have h₁ : ‖U (axis k::j)‖ ≤ U₀ := by
          simpa only [j,spatialWord_cons] using
            Uword (Fin.cons k J) (by omega)
        have h₂ : ‖U (axis k::axis k::j)‖ ≤ U₀ := by
          simpa only [j,spatialWord_cons] using
            Uword (Fin.cons k (Fin.cons k J)) hsb
        linarith only [h₀,h₁,h₂]
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  let B := ‖P‖*(12*D*U₀)
  have hB : 0 ≤ B := mul_nonneg P.opNorm_nonneg (by positivity)
  have hPt : ∀ᵐ x ∂(volume : Measure Space), ‖F x‖ ≤ B*‖a i x‖ := by
    filter_upwards [hSup₀] with x hx
    calc
      _ ≤ ‖P (a i x)‖*‖U j x‖ := (P (a i x)).le_opNorm _
      _ ≤ (‖P‖*‖a i x‖)*(12*D*U₀) :=
        mul_le_mul (P.le_opNorm _) hx (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [B]; ring
  have hMeas : AEStronglyMeasurable F (volume : Measure Space) :=
    (show Continuous (fun z : (L →L[ℝ] E) × L => z.1 z.2) from
      continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((P.continuous.comp (ha i).continuous).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable _))
  have hRepA := hRep i (by simpa [i] using hrm)
  have hMemA := (Lp.memLp (A i)).ae_eq hRepA
  have hF := hMemA.of_le_mul hMeas hPt
  have hAfield : lpNorm (a i) 2 volume = ‖A i‖ := by
    rw [← toReal_eLpNorm hMemA.1,eLpNorm_congr_ae hRepA.symm,← Lp.norm_def]
  have hDom : MemLp (B • fun x => ‖a i x‖) 2 (volume : Measure Space) := hMemA.norm.const_smul B
  have hLp : lpNorm F 2 volume ≤ lpNorm (B • fun x => ‖a i x‖) 2 volume := by
    rw [← toReal_eLpNorm hF.1,← toReal_eLpNorm hDom.1]
    apply ENNReal.toReal_mono hDom.eLpNorm_ne_top
    exact eLpNorm_mono_ae (hPt.mono fun x hx => by simpa [Real.norm_of_nonneg hB] using hx)
  rw [lpNorm_const_smul] at hLp
  change lpNorm F 2 volume ≤ ‖B‖*lpNorm (fun x => ‖a i x‖) 2 volume at hLp
  rw [Real.norm_of_nonneg hB,lpNorm_norm hMemA.1,hAfield] at hLp
  refine ⟨hF,hLp.trans ?_⟩
  have hAb : ‖A i‖ ≤ A₁ := (norm_weakWord_le_maximum A I).trans (hAhigh r hrm)
  calc
    _ ≤ B*A₁ := mul_le_mul_of_nonneg_left hAb hB
    _ = (12*D)*‖P‖*(A₁*U₀) := by dsimp only [B]; ring
    _ ≤ M*‖P‖*max (A₁*U₀) (A₀*U₁) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) P.opNorm_nonneg)
        (le_max_left ..) (mul_nonneg hA₁ hU₀.le) (mul_nonneg hM.le P.opNorm_nonneg)

set_option maxHeartbeats 10500000 in
theorem exists_commutator_spatialWord_productBound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a : List Space → Space → K) (A : List Space → HilbertSpatialL2 K)
      (U : List Space → HilbertSpatialL2 L),
      (∀ l, ContDiff ℝ ∞ (a l)) →
      (∀ l (i : Fin 3) x, fderiv ℝ (a l) x (axis i) = a (axis i::l) x) →
      ∀ {b m r s : ℕ}, 5 ≤ b → b < m → 2 ≤ r → r+s = m+1 →
      (∀ l : List Space, l.length ≤ m+1 → (A l : Space → K) =ᵐ[volume] a l) →
      (∀ l : List Space, l.length < m+1 → ∀ e, IsSpatialWeakDerivative e (A l) (A (e::l))) →
      (∀ l : List Space, l.length < m-1 → ∀ e, IsSpatialWeakDerivative e (U l) (U (e::l))) →
      ∀ {A₀ U₀ A₁ U₁ : ℝ}, 0 < A₀ → 0 < U₀ →
      (∀ k ≤ b, spatialWordMaximum A k ≤ A₀) → (∀ k ≤ b, spatialWordMaximum U k ≤ U₀) →
      (∀ k ≤ m+1, spatialWordMaximum A k ≤ A₁) → (∀ k ≤ m-1, spatialWordMaximum U k ≤ U₁) →
      ∀ (I : Fin r → Fin 3) (J : Fin s → Fin 3) (P : K →L[ℝ] L →L[ℝ] E),
      let i := (List.ofFn I).map axis
      let j := (List.ofFn J).map axis
      let F (x : Space) := P (a i x) (U j x)
      MemLp F 2 (volume : Measure Space) ∧ lpNorm F 2 volume ≤ C*‖P‖*max (A₁*U₀) (A₀*U₁) := by
  obtain ⟨C,hC,hProd⟩ := exists_spatialWord_productBound_twoEndpoints (K := K) (L := L) (E := E)
  refine ⟨C,hC,?_⟩
  intro a A U ha hd b m r s hb hbm hr hLen hRep hA hU A₀ U₀ A₁ U₁
    hA₀ hU₀ hAlow hUlow hAhigh hUhigh I J P
  exact hProd a A U ha hd (mA := m+1) (mU := m-1)
    (by omega) (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)
    hRep hA hU hA₀ hU₀ hAlow hUlow hAhigh hUhigh I J P

end ChaplyginBlowup
