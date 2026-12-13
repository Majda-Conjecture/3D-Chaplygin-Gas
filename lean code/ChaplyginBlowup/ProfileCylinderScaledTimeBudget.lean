import ChaplyginBlowup.ProfileCylinderScaledTime
import ChaplyginBlowup.SoundProfileFiniteResidualWordSum

/-! The physical mixed time words of the scaled periodic profile.
At each step, the slower term uses one actual additional time rate,
whereas the factor from the phase multiplies the angular derivative. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 11500000 in
theorem phaseScaledTimeOperatorWithin_mixedWord_le
    {T freq A r C H : ℝ} (hT : 0 < T) (hf : 1 ≤ freq) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hC : 0 ≤ C) (hH : 0 ≤ H) {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (φ : SpaceTime → ℝ) (F : SpaceTime × ℝ → E) (t : Icc (0:ℝ) T) (m k o : ℕ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := transverseLabelAngleAxis
    let a (z : ℝ × (Space × ℝ)) := fderivWithin ℝ φ S (z.1,z.2.1) (1,0)
    let J (u : ℝ × (Space × ℝ) → E) := profileSlabTimeWordJet d 1 u
    let out := J (cylinderProfile (phaseScaledTimeOperatorWithin S freq⁻¹ φ F)) k t m
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ F Ω →
    (∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T a j t) x l‖ ≤ C*weight (l+j) A r) →
    (∀ j ≤ k+1, ∀ l ≤ m+1, let u := J (cylinderProfile F) j t l
      MemLp u p ν ∧ lpNorm u p ν ≤ H*weight (l+j+o) A r) →
    MemLp out p ν ∧ lpNorm out p ν ≤
      (1+3*((k:ℝ)+1)*‖(lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)‖*C)*H*weight (m+k+(o+1)) A r := by
  intro I S Ω d a J out hφ hF ha hIn
  let Λ := I ×ˢ (univ : Set (Space × ℝ))
  let B : ℝ →L[ℝ] E →L[ℝ] E := lsmul ℝ ℝ
  let U := cylinderProfile F
  let Dt (z : ℝ × (Space × ℝ)) := derivWithin (fun s => U (s,z.2)) I z.1
  let Dθ (z : ℝ × (Space × ℝ)) := directional (d (Fin.last 3)) (fun x => U (z.1,x)) z.2
  let G (z : ℝ × (Space × ℝ)) := a z • Dθ z
  let M (z : ℝ × (Space × ℝ)) := freq⁻¹ • Dt z
  let wz := weight (m+k+(o+1)) A r
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hMap : MapsTo (fun z : ℝ × (Space × ℝ) => (z.1,z.2.1)) Λ S := fun _ hz =>
    ⟨hz.1,mem_univ _⟩
  have hProj : ContDiff ℝ ∞ (fun z : ℝ × (Space × ℝ) => (z.1,z.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hφ' : ContDiffOn ℝ ∞ a Λ := (((hφ.fderivWithin hs (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((1,0):SpaceTime)))).comp hProj.contDiffOn hMap)
  have hU : ContDiffOn ℝ ∞ U Λ := cylinderProfile_contDiffOn hF
  have hDt : ContDiffOn ℝ ∞ Dt Λ := (profileSlabTimeSlice_timeDerivative hT hU k t).1
  have hDθ : ContDiffOn ℝ ∞ Dθ Λ :=
    (profileSlabTimeSlice_directional hT (d (Fin.last 3)) hU k t).1
  have hM : ContDiffOn ℝ ∞ M Λ := hDt.const_smul _
  have hG : ContDiffOn ℝ ∞ G Λ := hφ'.smul hDθ
  have hEq := cylinderProfile_phaseScaledTimeOperatorWithin_eq (r := freq⁻¹)
    hT φ (hF.differentiableOn (by simp))
  have hEq' : EqOn (cylinderProfile (phaseScaledTimeOperatorWithin S freq⁻¹ φ F))
      (fun z => M z+G z) Λ := by
    simpa only [M,G,Dt,Dθ,d,transverseLabelAngleAxis,Fin.lastCases_last] using hEq
  have hTread : J Dt k t m = J U (k+1) t m := by
    change (fun x => 1 • orderedWordJet d (profileSlabTimeSlice T Dt k t) x m) =
      fun x => 1 • orderedWordJet d (profileSlabTimeSlice T U (k+1) t) x m
    rw [(profileSlabTimeSlice_timeDerivative hT hU k t).2]
  have hTime : MemLp (J M k t m) p ν ∧ lpNorm (J M k t m) p ν ≤ H*wz := by
    change MemLp (J (fun z => freq⁻¹ • Dt z) k t m) p ν ∧
      lpNorm (J (fun z => freq⁻¹ • Dt z) k t m) p ν ≤ H*wz
    rw [show J (fun z => freq⁻¹ • Dt z) k t m = freq⁻¹ • J Dt k t m from
      profileSlabTimeWordJet_const_smul_closed hT hDt freq⁻¹ 1 t k m,hTread]
    obtain ⟨hMem,hNorm⟩ := hIn (k+1) le_rfl m (Nat.le_succ m)
    refine ⟨hMem.const_smul _,?_⟩
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hf))]
    exact (mul_le_of_le_one_left lpNorm_nonneg (inv_le_one_of_one_le₀ hf)).trans
      (by simpa only [wz,Nat.add_assoc,Nat.add_comm 1 o] using hNorm)
  have hAng (j : ℕ) (hj : j ≤ k) (l : ℕ) (hl : l ≤ m) :
      MemLp (J Dθ j t l) p ν ∧ lpNorm (J Dθ j t l) p ν ≤ H*weight (l+j+(o+1)) A r := by
    obtain ⟨hMem,hNorm⟩ := hIn j (hj.trans (Nat.le_succ k)) (l+1) (Nat.succ_le_succ hl)
    have h := memLp_and_lpNorm_profileSlabTimeWordJet_directional_le
      (ν := ν) hT d (Fin.last 3) 1 hU l j t hMem
    refine ⟨h.1,h.2.trans (hNorm.trans_eq ?_)⟩
    congr 2
    omega
  have hProd := memLp_and_lpNorm_profileSlabTimeWordJet_bilinear_le_totalWeight (ν := ν)
    hT hp d B a Dθ t m k 0 (o+1) 1 hA hr (fun _ => C) (fun _ => H)
    hφ' hDθ (fun _ _ => hC) (fun _ _ => hH)
    (fun j hj l hl x => by simpa only [Nat.add_zero] using ha j hj l hl x) hAng
  have hProd' : MemLp (J G k t m) p ν ∧
      lpNorm (J G k t m) p ν ≤ (3*((k:ℝ)+1)*‖B‖*C)*H*wz := by
    change MemLp (J G k t m) p ν ∧ lpNorm (J G k t m) p ν ≤ _
    refine ⟨hProd.1,hProd.2.trans_eq ?_⟩
    simp only [Nat.add_zero,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,
      Nat.cast_one,wz]
    ring
  have hSlice : profileSlabTimeSlice T (fun z => M z+G z) k t =
      fun x => profileSlabTimeSlice T M k t x+profileSlabTimeSlice T G k t x := by
    funext x
    have path : ContDiff ℝ ∞ (fun s : ℝ => (s,x)) := contDiff_id.prodMk contDiff_const
    have maps : MapsTo (fun s : ℝ => (s,x)) I Λ := fun _ hz => ⟨hz,mem_univ _⟩
    exact iteratedDerivWithin_fun_add t.property (uniqueDiffOn_Icc hT)
      (contDiffOn_infty.mp (hM.comp path.contDiffOn maps) k t t.property)
      (contDiffOn_infty.mp (hG.comp path.contDiffOn maps) k t t.property)
  have hAdd : J (fun z => M z+G z) k t m = J M k t m+J G k t m := by
    funext x
    let f := profileSlabTimeSlice T M k t
    let g := profileSlabTimeSlice T G k t
    have hArray : orderedWordJet d (fun y => f y+g y) x m =
        orderedWordJet d f x m+orderedWordJet d g x m := by
      apply PiLp.ext
      intro w
      exact orderedDerivative_add isOpen_univ (List.ofFn (d ∘ w))
        (profileSlabTimeSlice_contDiff hT hM k t).contDiffOn
        (profileSlabTimeSlice_contDiff hT hG k t).contDiffOn (mem_univ x)
    simp only [Pi.add_apply]
    change 1 • orderedWordJet d (profileSlabTimeSlice T (fun z => M z+G z) k t) x m =
      1 • orderedWordJet d f x m+1 • orderedWordJet d g x m
    rw [hSlice,hArray,smul_add]
  have hout : out = J M k t m+J G k t m :=
    (profileSlabTimeWordJet_congr_closed hEq' 1 t k m).trans hAdd
  rw [hout]
  refine ⟨hTime.1.add hProd'.1,(lpNorm_add_le hTime.1 hp).trans ?_⟩
  exact (add_le_add hTime.2 hProd'.2).trans_eq (by dsimp only [wz,B]; ring)

end ChaplyginBlowup.Acoustic
