import ChaplyginBlowup.SeedPreparedCorrectedCenter
import ChaplyginBlowup.SeedFiniteCenterSlowTime
import ChaplyginBlowup.SeedPreparedNormalAllTime

/-! The whole central remainder of the corrected physical velocity,
on the same slow-time interval and with the same finite profiles.
The two remaining finite sums are the space-angle derivatives from
the separated profile estimate in the supplement. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

set_option backward.isDefEq.respectTransparency false in
theorem PreparedFiniteSeedHistory.corrected_center_C1
    {speed A Q At Qt B R P r M Mt : ℝ}
    (hB : 0 ≤ B) (hR : 0 < R) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X τ μ freq α radius bound F : ℝ} {N : ℕ}
      {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
      2 ≤ X → 0 < τ → 0 < μ → μ ≤ 1 → 1 ≤ N → 1 ≤ freq → 0 ≤ F →
      ∀ (exactFlow : Flow) (ζ : Fin 3 → ℝ → Space → AcousticFibre),
      let T := τ/μ
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let Ω := S ×ˢ (univ : Set ℝ)
      let Z (z : SpaceTime) : SoundState := (exactFlow.v z.1 z.2,(exactFlow.ρ z.1 z.2)⁻¹)
      let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
      let U (z : SpaceTime) := W z + ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
      let δ (z : SpaceTime) := soundFibreEquiv (Z z-U z)
      let vel (j : ℕ) (z : SpaceTime × ℝ) := (V j z).fst
      let vt (j : ℕ) (z : SpaceTime × ℝ) := fderivWithin ℝ (vel j) Ω z ((1,0),0)
      let J (j : ℕ) (t : ℝ) := fderiv ℝ (fun y : Space × ℝ => vel j ((t,y.1),y.2)) (0,0)
      let Jt (j : ℕ) (t : ℝ) := fderiv ℝ (fun y : Space × ℝ => vt j ((t,y.1),y.2)) (0,0)
      let rem (s : ℝ) := let t := s/μ
        μ⁻¹ • fderiv ℝ (exactFlow.v t) 0 -
          (μ⁻¹ • fderiv ℝ (w.v t) 0 +
            (μ⁻¹*(angularWidth X)⁻¹) • (innerSL ℝ (m (t,0))).smulRight (a (t,0)))
      ContDiffOn ℝ ∞ Z S → (∀ t ∈ I, ∀ x, ζ 0 t x = δ (t,x)) →
      (∀ t x, HasDerivAt (fun t' => ζ 0 t' x) (ζ 1 t x) t) →
      (∀ (i : Fin 2) (j : Fin 3) t, t ∈ I → conjugatingWeight α radius 0 *
        ‖orderedDerivative [axis j] (ζ i.castSucc t) 0‖ ≤ bound) →
      (∀ t ∈ I, (∑ j ∈ Finset.Icc 2 N, ‖J j t‖) ≤ F*μ ∧
        (∑ j ∈ Finset.Icc 2 N, ‖Jt j t‖) ≤ F*μ^2) → bound ≤ F*μ^2*freq⁻¹ →
      ContDiffOn ℝ 1 rem (Icc 0 τ) ∧ ∀ s ∈ Icc 0 τ,
        ‖rem s‖ ≤ C*F*freq⁻¹ ∧ ‖derivWithin rem (Icc 0 τ) s‖ ≤ C*F*freq⁻¹ := by
  obtain ⟨M₀,R₀,h₀,hR₀,normal⟩ := PreparedFiniteSeedHistory.normal_time_grades 1
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  refine ⟨4+2*M₀,by positivity,?_⟩
  intro X τ μ freq α radius bound F N w φ m a P₂ V K data hX hτ hμ hμ₁ hN hf hF
    exactFlow ζ T I S Ω Z W U δ vel vt J Jt rem smZ match₀ rate jets sums small
  have n := normal hτ hμ hμ₁ data
  have exactAt := data.corrected_center hX hτ hμ hN hf exactFlow ζ smZ match₀ rate jets
  have finiteAt := data.center_tail_slow_time hτ hμ hf
  have hT : 0 < T := div_pos hτ hμ
  have μi := (inv_pos.mpr hμ).le
  have fi := (inv_pos.mpr (zero_lt_one.trans_le hf)).le
  have along : ContDiff ℝ ∞ (fun s : ℝ => (s/μ,(0:Space))) :=
    (contDiff_id.div_const μ).prodMk contDiff_const
  have maps : MapsTo (fun s : ℝ => (s/μ,(0:Space))) (Icc 0 τ) S := fun _ hs =>
    ⟨⟨div_nonneg hs.1 hμ.le,div_le_div_of_nonneg_right hs.2 hμ.le⟩,mem_univ _⟩
  have reg := data
  obtain ⟨_,_,_,_,_,_,smW,_,smM,smA,_⟩ := reg
  have jac (v : SpaceTime → Space) (hv : ContDiffOn ℝ ∞ v S) :
      ContDiffOn ℝ ∞ (fun s : ℝ => fderiv ℝ (fun x => v (s/μ,x)) 0) (Icc 0 τ) :=
    (closedSlab_spatialJacobian_time_derivative hT hv).1.comp along.contDiffOn maps
  have smooth : ContDiffOn ℝ ∞ rem (Icc 0 τ) :=
    ((jac (fun z => exactFlow.v z.1 z.2) smZ.fst).const_smul μ⁻¹).sub
      (((jac (fun z => w.v z.1 z.2) smW.fst).const_smul μ⁻¹).add
        ((((innerSL ℝ (E := Space)).contDiff.comp_contDiffOn (smM.comp along.contDiffOn maps)).smulRight
          (smA.comp along.contDiffOn maps)).const_smul (μ⁻¹*(angularWidth X)⁻¹)))
  refine ⟨smooth.of_le (by simp),?_⟩
  let L := Icc (0:ℝ) τ
  let Y (t : ℝ) := (ContinuousLinearMap.id ℝ Space).prod (freq • innerSL ℝ (m (t,0)))
  let mt (t : ℝ) := fderivWithin ℝ m S (t,0) (1,0)
  let Yt (t : ℝ) := (0 : Space →L[ℝ] Space).prod (freq • innerSL ℝ (mt t))
  let tail (s : ℝ) := μ⁻¹ • ∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j • (J j (s/μ)).comp (Y (s/μ))
  let corr (s : ℝ) := μ⁻¹ • fderiv ℝ (fun x => (δ (s/μ,x)).snd) 0
  have identify : EqOn rem (tail+corr) L := fun s hs => sub_eq_iff_eq_add'.mpr (exactAt s hs).1
  intro s hs
  let t := s/μ
  have ht : t ∈ I := (maps hs).1
  let fd := (μ⁻¹)^2 • ∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j • ((Jt j t).comp (Y t)+(J j t).comp (Yt t))
  let cd := (μ⁻¹)^2 • fderiv ℝ (fun x => (ζ 1 t x).snd) 0
  obtain ⟨_,value,dc,costC⟩ := exactAt s hs
  obtain ⟨df,costF⟩ := finiteAt s hs
  have full : HasDerivWithinAt rem (fd+cd) L s := (df.add dc).congr_of_mem identify hs
  have hm0 : ‖m (t,0)‖ ≤ M₀ := by
    simpa [orderedDerivativeWithin,orderedDerivative] using n ⟨t,ht⟩ 0 (Nat.zero_le _) [] 0
  have hm1 : ‖mt t‖ ≤ M₀*μ := by
    simpa [mt,orderedDerivativeWithin,orderedDerivative] using n ⟨t,ht⟩ 1 le_rfl [] 0
  obtain ⟨hj,hjt⟩ := sums t ht
  have r0 : ‖rem s‖ ≤ μ⁻¹*(freq⁻¹*(1+‖m (t,0)‖)*(∑ j ∈ Finset.Icc 2 N, ‖J j t‖))+μ⁻¹*(3*bound) := by
    rw [identify hs]
    exact value
  have r1 : ‖derivWithin rem L s‖ ≤ (μ⁻¹)^2*(freq⁻¹*(1+‖m (t,0)‖)*(∑ j ∈ Finset.Icc 2 N, ‖Jt j t‖)+
      freq⁻¹*‖mt t‖*(∑ j ∈ Finset.Icc 2 N, ‖J j t‖))+(μ⁻¹)^2*(3*bound) := by
    rw [full.derivWithin (uniqueDiffOn_Icc hτ s hs)]
    exact (norm_add_le _ _).trans (add_le_add costF costC)
  constructor
  · apply r0.trans
    calc
      _ ≤ μ⁻¹*(freq⁻¹*(1+M₀)*(F*μ))+μ⁻¹*(3*(F*μ^2*freq⁻¹)) := by gcongr
      _ = (1+M₀)*(F*freq⁻¹)+3*(F*freq⁻¹)*μ := by field_simp
      _ ≤ (1+M₀)*(F*freq⁻¹)+3*(F*freq⁻¹)*1 := by gcongr
      _ ≤ (4+2*M₀)*F*freq⁻¹ := by nlinarith only [mul_nonneg h₀.le (mul_nonneg hF fi)]
  · apply r1.trans
    calc
      _ ≤ (μ⁻¹)^2*(freq⁻¹*(1+M₀)*(F*μ^2)+freq⁻¹*(M₀*μ)*(F*μ))+(μ⁻¹)^2*(3*(F*μ^2*freq⁻¹)) := by gcongr
      _ = (4+2*M₀)*F*freq⁻¹ := by field_simp; ring

end ChaplyginBlowup.Seed
