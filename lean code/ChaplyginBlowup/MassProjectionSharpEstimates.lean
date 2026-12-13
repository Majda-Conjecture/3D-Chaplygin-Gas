import ChaplyginBlowup.MassGradientSpatialRegularity
import ChaplyginBlowup.MassProjectionFixedComparison
import ChaplyginBlowup.SharpSpatialCommutator
import ChaplyginBlowup.WeakMultiplierTameNorm
import ChaplyginBlowup.SpatialL2ListSum

/-! The two orders of the mass projection in (3.72) and in the estimate of
Dz preceding (3.74). Coercivity is applied to the same variational gradient
at every order. All high density derivatives multiply only the fixed low
norm of the source. The density itself may have a nonzero far-field value. -/

noncomputable section

open Set Filter MeasureTheory Finset ContinuousLinearMap
open scoped ENNReal ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Helmholtz

open Acoustic TimeSobolev Variational
open Sobolev (coordinateJet sharp_commutator_weak_wordSum)

private theorem iterate_word_bound {b m : ℕ} (hbm : b ≤ m)
    (V : List (Fin 3) → ℝ) {S R : ℝ} (hS : 0 ≤ S) (hR : 0 ≤ R)
    (hBase : ∀ I : List (Fin 3), I.length ≤ b → V I ≤ S)
    (hStep : ∀ k, b ≤ k → k < m → ∀ M : ℝ, 0 ≤ M →
      (∀ I : List (Fin 3), I.length ≤ k → V I ≤ M) →
      ∀ I : List (Fin 3), I.length = k+1 → V I ≤ S+R*M) :
    ∀ I : List (Fin 3), I.length ≤ m → V I ≤ (1+R)^(m-b)*S := by
  have hOne : 1 ≤ 1+R := le_add_of_nonneg_right hR
  have aux (k : ℕ) (hk : b ≤ k) :
      k ≤ m → ∀ I : List (Fin 3), I.length ≤ k → V I ≤ (1+R)^(k-b)*S := by
    induction k,hk using Nat.le_induction with
    | base => simpa only [Nat.sub_self,pow_zero,one_mul] using (fun (_ : b ≤ m) => hBase)
    | succ k hk ih =>
      intro hm I hI
      let M := (1+R)^(k-b)*S
      have hPow : 1 ≤ (1+R)^(k-b) := one_le_pow₀ hOne
      have hM : S ≤ M := le_mul_of_one_le_left hS hPow
      have hM₀ : 0 ≤ M := hS.trans hM
      have hNext : (1+R)^(k+1-b)*S = M+R*M := by
        rw [show k+1-b = (k-b)+1 by omega,pow_succ]
        dsimp only [M]
        ring
      rw [hNext]
      by_cases hOld : I.length ≤ k
      · exact (ih (by omega) I hOld).trans (le_add_of_nonneg_right (mul_nonneg hR hM₀))
      · exact (hStep k hk (by omega) M hM₀ (ih (by omega)) I (by omega)).trans
          (add_le_add hM le_rfl)
  exact aux m hbm le_rfl

private theorem densityWord_eq_smul {ρ : Space → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (l : List Space) (x : Space) :
    orderedDerivative l (densityOperator ρ) x =
      orderedDerivative l ρ x • (ContinuousLinearMap.id ℝ Space) := by
  let P : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
  exact orderedDerivative_map isOpen_univ l P hρ.contDiffOn (mem_univ x)

private theorem densityCommutator_norm {ρ : Space → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {m : ℕ} (hAs : ∀ l : List Space, l.length ≤ m →
      MemLp (orderedDerivative l (densityOperator ρ)) ∞ (volume : Measure Space))
    (V : List Space → SpatialL2) (I : List (Fin 3)) (hI : I.length ≤ m) :
    let B (l : List Space) : SpatialL2 →L[ℝ] SpatialL2 :=
      if hl : l.length ≤ m then spatialCoefficientL2 (hAs l hl) else 0
    let f (p : List (Fin 3) × List (Fin 3)) (x : Space) :=
      coordinateJet ρ p.1 x • V (p.2.map axis) x
    ‖spatialWeakCommutator B V (I.map axis)‖ =
      lpNorm ((commutatorPartitions I).map f).sum 2 volume := by
  intro B f
  have he : (spatialWeakCommutator B V (I.map axis) : Space → Space) =ᵐ[volume]
      ((commutatorPartitions I).map f).sum := by
    unfold spatialWeakCommutator
    rw [commutatorPartitions_map,List.map_map]
    apply spatialL2_coe_listSum
    intro p hp
    have h := derivativePartitions_length (List.mem_filter.mp hp).1
    have hl : (p.1.map axis).length ≤ m := by rw [List.length_map]; omega
    change (B (p.1.map axis) (V (p.2.map axis)) : Space → Space) =ᵐ[volume] f p
    rw [show B (p.1.map axis) = spatialCoefficientL2 (hAs _ hl) from dif_pos hl]
    filter_upwards [spatialCoefficientL2_ae (hAs _ hl) (V (p.2.map axis))] with x hx
    rw [hx,densityWord_eq_smul hρ]
    rfl
  have hm := (Lp.memLp (spatialWeakCommutator B V (I.map axis))).1.congr he
  rw [Lp.norm_def,eLpNorm_congr_ae he,toReal_eLpNorm hm]

private theorem sharp_order_factor_mono {k m : ℕ} (h : k ≤ m) :
    Real.exp (3*((k:ℝ)+1)^2*Real.log ((k:ℝ)+2)) ≤
      Real.exp (3*((m:ℝ)+1)^2*Real.log ((m:ℝ)+2)) := by
  have hkm : (k:ℝ) ≤ m := by exact_mod_cast h
  apply Real.exp_le_exp.mpr
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add hkm (le_refl (1:ℝ))) 2) (by norm_num))
    (Real.log_le_log (by positivity) (add_le_add hkm (le_refl (2:ℝ))))
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (by positivity)

set_option maxHeartbeats 10000000 in
/-- Per spatial word, (3.72) for both parts of the actual mass projection.
F₀ and F₁ bound only derivatives of the given source q, not derivatives of
the unknown projected field. H enters the right side only as H*F₀. -/
theorem exists_massProjection_sharp_word_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {b m : ℕ}, 2 ≤ b → b ≤ m →
    ∀ {ρ : Space → ℝ}, ContDiff ℝ ∞ ρ →
    ∀ {κ d : ℝ}, 0 < κ → (∀ x, κ ≤ ρ x ∧ ρ x ≤ d) →
    (∀ l : List Space, l.length ≤ m →
      MemLp (orderedDerivative l (densityOperator ρ)) ∞ (volume : Measure Space)) →
    (∀ l : List Space, l.length < m →
      ContDiff ℝ 1 (orderedDerivative l (densityOperator ρ)) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ (orderedDerivative l (densityOperator ρ)) x‖ ≤ D) →
    ∀ (q : List Space → SpatialL2), HasSpatialWeakDerivativesTo m q →
    ∃ (u : List Space → SpatialL2) (J : SpatialL2 →L[ℝ] Fields (massMeasure ρ)),
      HasSpatialWeakDerivativesTo m u ∧
      (∀ v : SpatialL2, (J v : Space → Space) =ᵐ[massMeasure ρ] v) ∧
      J (u []) = projection (massMeasure ρ) (J (q [])) ∧
      ∀ {L H F₀ F₁ : ℝ}, 0 ≤ L → 0 ≤ H → 0 ≤ F₀ → F₀ ≤ F₁ →
      (∀ I : List (Fin 3), I ≠ [] → I.length ≤ b →
        ∀ᵐ x ∂(volume : Measure Space), ‖coordinateJet ρ I x‖ ≤ L) →
      (∀ I : List (Fin 3), I ≠ [] → I.length ≤ m →
        eLpNorm (coordinateJet ρ I) 2 volume ≤ ENNReal.ofReal H) →
      (∀ I : List (Fin 3), I.length ≤ b → ‖q (I.map axis)‖ ≤ F₀) →
      (∀ I : List (Fin 3), I.length ≤ m → ‖q (I.map axis)‖ ≤ F₁) →
      let K₀ := (1+(2:ℝ)^b*L/κ)^b*((κ+d)/κ)
      let E := Real.exp (3*((m:ℝ)+1)^2*Real.log ((m:ℝ)+2))
      let K₁ := (1+E*L/κ)^(m-b)*(K₀+(κ+d)/κ+E/κ*(12*C*K₀))
      let V (l : List Space) := q l-u l
      (∀ I : List (Fin 3), I.length ≤ b →
        ‖V (I.map axis)‖ ≤ K₀*F₀ ∧ ‖u (I.map axis)‖ ≤ (1+K₀)*F₀) ∧
      (∀ I : List (Fin 3), I.length ≤ m →
        ‖V (I.map axis)‖ ≤ K₁*(F₁+H*F₀) ∧
        ‖u (I.map axis)‖ ≤ (1+K₁)*(F₁+H*F₀)) := by
  obtain ⟨C,hC,hEmb⟩ := exists_weakHilbert_wordEssSupBound (K := Space)
  refine ⟨C,hC,?_⟩
  intro b m hb hbm ρ hρ κ d hκ hRange hAs hCs q hq
  have hd : 0 ≤ d := hκ.le.trans ((hRange 0).1.trans (hRange 0).2)
  have hρbound (x : Space) : ‖ρ x‖ ≤ d := by
    rw [Real.norm_of_nonneg (hκ.le.trans (hRange x).1)]
    exact (hRange x).2
  have hρmem : MemLp ρ ∞ (volume : Measure Space) := memLp_top_of_bound
    hρ.continuous.aestronglyMeasurable d (Eventually.of_forall hρbound)
  let B (l : List Space) : SpatialL2 →L[ℝ] SpatialL2 :=
    if hl : l.length ≤ m then spatialCoefficientL2 (hAs l hl) else 0
  let W := gradientSpace (volume : Measure Space)
  obtain ⟨u,hu,hMass,hFixed⟩ := exists_massGradient_spatialWeakDerivatives m hρmem hκ
    (Eventually.of_forall fun x => (hRange x).1) hAs hCs q hq
  obtain ⟨J,_,hJ,hProj⟩ := exists_massProjection_fixedComparison hρ.continuous hκ hd
    (fun x => (hRange x).1) (fun x => (hRange x).2)
  refine ⟨u,J,hu,hJ,hProj (q []) (u []) (hFixed [] (Nat.zero_le _)).1 hMass,?_⟩
  intro L H F₀ F₁ hL hH hF₀ hF hρlo hρhi hqlo hqhi K₀ E K₁ V
  have hB₀ : ‖B []‖ ≤ d := by
    rw [show B [] = spatialCoefficientL2 (hAs [] (Nat.zero_le _)) from dif_pos (Nat.zero_le _)]
    apply spatialCoefficientL2_norm_le _ hd
    exact Eventually.of_forall fun x => by
      change ‖ρ x • (ContinuousLinearMap.id ℝ Space)‖ ≤ d
      simpa only [norm_smul,norm_id,mul_one] using hρbound x
  have hOrder (I : List (Fin 3)) (hI : I.length ≤ m) :
      ‖V (I.map axis)‖ ≤ ((κ+d)*‖q (I.map axis)‖+‖spatialWeakCommutator B V (I.map axis)‖)/κ := by
    let l := I.map axis
    have hl : l.length ≤ m := by simpa only [l,List.length_map] using hI
    have hA := (hFixed l hl).2.2
    change κ*‖u l‖ ≤ ‖W.starProjection (B [] (q l)+spatialWeakCommutator B V l)‖ at hA
    have hP := hA.trans ((W.norm_starProjection_apply_le _).trans ((norm_add_le _ _).trans
      (add_le_add ((B []).le_of_opNorm_le hB₀ (q l)) le_rfl)))
    apply (le_div_iff₀ hκ).mpr
    calc
      ‖V l‖*κ ≤ (‖q l‖+‖u l‖)*κ :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) hκ.le
      _ = κ*‖q l‖+κ*‖u l‖ := by ring
      _ ≤ κ*‖q l‖+(d*‖q l‖+‖spatialWeakCommutator B V l‖) := add_le_add_right hP _
      _ = _ := by ring
  let A := (κ+d)/κ
  let R₀ := (2:ℝ)^b*L/κ
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hK₀ : 0 ≤ K₀ := by change 0 ≤ (1+R₀)^b*A; positivity
  have hBasic {I : List (Fin 3)} (hI : I.length ≤ m) {f g : ℝ}
      (hf : ‖q (I.map axis)‖ ≤ f) (hg : ‖spatialWeakCommutator B V (I.map axis)‖ ≤ g) :
      ‖V (I.map axis)‖ ≤ A*f+g/κ := by
    apply (hOrder I hI).trans
    calc
      _ ≤ ((κ+d)*f+g)/κ := div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hf (by positivity)) hg) hκ.le
      _ = _ := by dsimp only [A]; ring
  have hBLo (I : List (Fin 3)) (hne : I ≠ []) (hl : I.length ≤ b) : ‖B (I.map axis)‖ ≤ L := by
    have hm : (I.map axis).length ≤ m := by simpa only [List.length_map] using hl.trans hbm
    rw [show B (I.map axis) = spatialCoefficientL2 (hAs _ hm) from dif_pos hm]
    apply spatialCoefficientL2_norm_le _ hL
    filter_upwards [hρlo I hne hl] with x hx
    rw [densityWord_eq_smul hρ,norm_smul,norm_id,mul_one]
    exact hx
  have hLow (I : List (Fin 3)) (hI : I.length ≤ b) : ‖V (I.map axis)‖ ≤ K₀*F₀ := by
    have hInd := iterate_word_bound (b := 0) (m := b) (Nat.zero_le _)
      (fun J => ‖V (J.map axis)‖) (mul_nonneg hA₀ hF₀) hR₀
    have hZero (J : List (Fin 3)) (hj : J.length ≤ 0) : ‖V (J.map axis)‖ ≤ A*F₀ := by
      have hz : J = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hj)
      subst J
      simpa only [List.map_nil,spatialWeakCommutator_nil,norm_zero,zero_div,add_zero] using
        hBasic (I := []) (Nat.zero_le _) (hqlo [] (Nat.zero_le _))
          (le_refl ‖spatialWeakCommutator B V ([] : List Space)‖)
    apply (hInd hZero ?_ I hI).trans_eq
    · simp only [Nat.sub_zero,K₀,R₀,A,mul_assoc]
    · intro k _ hk M hM hPrev J hj
      have hjb : J.length ≤ b := by omega
      have hComm := norm_spatialWeakCommutator_le_of_operatorBound B V J hL hM
        (fun l hne hl => hBLo l hne (hl.trans hjb)) (fun r hr => by
          apply Finset.sup'_le
          intro w _
          exact hPrev (List.ofFn w) (by rw [List.length_ofFn]; omega))
      have hSize := hComm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hjb) hL) hM)
      exact (hBasic (hjb.trans hbm) (hqlo J hjb) hSize).trans_eq (by dsimp only [R₀]; ring)
  have hV : HasSpatialWeakDerivativesTo m V := fun l e hl => (hq l e hl).sub (hu l e hl)
  let S₀ := 12*C*K₀*F₀
  have hS₀ : 0 ≤ S₀ := by dsimp only [S₀]; positivity
  have hSup : ∀ᵐ x ∂(volume : Measure Space), ‖V [] x‖ ≤ S₀ := by
    have hB := (hEmb V m (fun l hl e => hV l e hl) [] (by simp only [List.length_nil,zero_add]; omega)).1
    have hTerm (i : Fin 3) : ‖V []‖+2*‖V [axis i]‖+‖V [axis i,axis i]‖ ≤ 4*(K₀*F₀) := by
      have h0 := hLow [] (Nat.zero_le _)
      have h1 := hLow [i] (by simp; omega)
      have h2 := hLow [i,i] (by simp; omega)
      simp only [List.map_cons,List.map_nil] at h0 h1 h2
      linarith
    filter_upwards [hB] with x hx
    refine hx.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hTerm i) hC.le).trans_eq ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,S₀]
    ring
  have hE : 0 ≤ E := (Real.exp_pos _).le
  let R₁ := E*L/κ
  let S := (K₀+A+E/κ*(12*C*K₀))*(F₁+H*F₀)
  have hR₁ : 0 ≤ R₁ := by dsimp only [R₁]; positivity
  have hF₁ : 0 ≤ F₁ := hF₀.trans hF
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hSL : K₀*F₀ ≤ S := by
    exact (mul_le_mul_of_nonneg_left hF hK₀).trans (mul_le_mul
      ((le_add_of_nonneg_right hA₀).trans (le_add_of_nonneg_right (by positivity)))
      (le_add_of_nonneg_right (mul_nonneg hH hF₀)) hF₁ (by positivity))
  have hSF : A*F₁+E/κ*(H*S₀) ≤ S := by
    dsimp only [S,S₀]
    have hM₀ := mul_nonneg hH hF₀
    have hK := mul_nonneg (div_nonneg hE hκ.le) (show 0 ≤ 12*C*K₀ by positivity)
    nlinarith only [mul_nonneg hK₀ (add_nonneg hF₁ hM₀),mul_nonneg hA₀ hM₀,mul_nonneg hK hF₁]
  have hHigh (I : List (Fin 3)) (hI : I.length ≤ m) : ‖V (I.map axis)‖ ≤ K₁*(F₁+H*F₀) := by
    have hInd := iterate_word_bound hbm (fun J => ‖V (J.map axis)‖) hS hR₁
    apply (hInd (fun J hj => (hLow J hj).trans hSL) ?_ I hI).trans_eq
    · simp only [S,R₁,K₁,A,mul_assoc]
    · intro k hbk hkm M hM hPrev J hj
      have hOp := sharp_commutator_weak_wordSum hρ (n := k) (by omega) V
        (fun l e hl => hV l e (by omega)) hL hH hS₀ hM
        (fun i => hρlo [i] (by simp) (by simp; omega)) hSup
        (fun i l hl => by
          have hNe : l++[i] ≠ [] := by simp
          have hlen : (l++[i]).length ≤ m := by simp only [List.length_append,List.length_singleton]; omega
          simpa only [coordinateJet,List.map_append,List.map_cons,List.map_nil,
            orderedDerivative_append_eq,orderedDerivative] using hρhi (l++[i]) hNe hlen)
        hPrev J hj
      have hjm : J.length ≤ m := by omega
      have hComm := (densityCommutator_norm hρ hAs V J hjm).trans_le
        (hOp.2.trans (mul_le_mul_of_nonneg_right (sharp_order_factor_mono hjm)
          (add_nonneg (mul_nonneg hL hM) (mul_nonneg hH hS₀))))
      calc
        ‖V (J.map axis)‖ ≤ A*F₁+E*(L*M+H*S₀)/κ := hBasic hjm (hqhi J hjm) hComm
        _ = (A*F₁+E/κ*(H*S₀))+R₁*M := by dsimp only [R₁]; ring
        _ ≤ _ := add_le_add hSF le_rfl
  have hRec (l : List Space) : ‖u l‖ ≤ ‖q l‖+‖V l‖ := by
    rw [show u l = q l-V l from (sub_sub_cancel (q l) (u l)).symm] at ⊢
    exact norm_sub_le _ _
  constructor
  · intro I hi
    exact ⟨hLow I hi, (hRec _).trans ((add_le_add (hqlo I hi) (hLow I hi)).trans_eq (by ring))⟩
  · intro I hi
    have hsum : ‖q (I.map axis)‖ ≤ F₁+H*F₀ := (hqhi I hi).trans
      (le_add_of_nonneg_right (mul_nonneg hH hF₀))
    exact ⟨hHigh I hi,(hRec _).trans ((add_le_add hsum (hHigh I hi)).trans_eq (by ring))⟩

end ChaplyginBlowup.Helmholtz

