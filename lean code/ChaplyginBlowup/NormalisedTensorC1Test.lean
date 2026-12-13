import ChaplyginBlowup.NormalisedMaterialGraph
import ChaplyginBlowup.ClosedSlabFlowRates

/-! Take the original tensor tests back along the actual inverse flow.
The square-root mass cancels the half-residual inside their first
material derivative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Distributions RealInnerProductSpace ENNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 11000000 in
theorem exists_normalisedTensorC1Test {T : ℝ} (hT : 0 < T)
    {X Y v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContinuousOn X (slabInterior T))
    (hY : ContDiffOn ℝ 1 Y (slabInterior T))
    (hM : ContDiffOn ℝ 1 (fun z => (Real.sqrt (lagrangianMass X ρ z))⁻¹) (slabInterior T))
    (hODE : ∀ (t : Icc (0:ℝ) T) a, HasDerivWithinAt (fun s => X (s,a))
      (v (flowLift X (t,a))) (Icc 0 T) (t:ℝ))
    (hMass : ∀ (t : Icc (0:ℝ) T) a, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,a))
      (γ (flowLift X (t,a))*lagrangianMass X ρ (t,a)) (Icc 0 T) (t:ℝ))
    (hXY : ∀ z ∈ (slabInterior T : Set SpaceTime), flowLift Y (flowLift X z) = z)
    (hYX : ∀ y ∈ (slabInterior T : Set SpaceTime), flowLift X (flowLift Y y) = y)
    (hw : ∀ z ∈ (slabInterior T : Set SpaceTime), 0 < lagrangianMass X ρ z)
    (χ : 𝓓(timeInterior T,ℝ)) (φ : SpatialTest Space) :
    ∃ ψ : SpaceTime → Space, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ slabInterior T ∧
      ∀ z ∈ (slabInterior T : Set SpaceTime),
        pullNormalised X ρ ψ z = χ z.1 • φ z.2 ∧
        pullNormalised X ρ (fun y => materialDerivative v ψ y+(γ y/2) • ψ y) z =
          deriv (χ : ℝ → ℝ) z.1 • φ z.2 := by
  let S := (slabInterior T : Set SpaceTime)
  let M (z : SpaceTime) := (Real.sqrt (lagrangianMass X ρ z))⁻¹
  let F (y : SpaceTime) := (M (flowLift Y y)*χ y.1) • φ (Y y)
  let L : Set SpaceTime := tsupport (χ : ℝ → ℝ) ×ˢ tsupport (φ : Space → Space)
  let K := flowLift X '' L
  have hL : L ⊆ S := fun z hz => ⟨χ.tsupport_subset hz.1,mem_univ _⟩
  have hK : IsCompact K :=
    (χ.hasCompactSupport.isCompact.prod φ.hasCompactSupport.isCompact).image_of_continuousOn
      ((continuous_fst.continuousOn.prodMk hX).mono hL)
  have hKS : K ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(hL hz).1,mem_univ _⟩
  have hSupp : Function.support F ⊆ K := by
    intro y hy
    have hχ : χ y.1 ≠ 0 := fun h => hy (by simp [F,h])
    have hφ : φ (Y y) ≠ 0 := fun h => hy (by simp [F,h])
    have hYS : y ∈ S := ⟨χ.tsupport_subset (subset_tsupport _ hχ),mem_univ _⟩
    refine ⟨flowLift Y y,?_,hYX y hYS⟩
    exact ⟨subset_tsupport _ hχ,subset_tsupport _ hφ⟩
  have hts : tsupport F ⊆ K := closure_minimal hSupp hK.isClosed
  have hFOn : ContDiffOn ℝ 1 F S := by
    have hFY : ContDiffOn ℝ 1 (flowLift Y) S :=
      contDiff_fst.contDiffOn.prodMk hY
    have hFYmap : MapsTo (flowLift Y) S S := fun y hy => ⟨hy.1,mem_univ _⟩
    exact ((hM.comp hFY hFYmap).mul
      (((χ.contDiff.of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))).comp contDiff_fst).contDiffOn)).smul
      ((φ.contDiff.of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))).comp_contDiffOn hY)
  have hF : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ S
    · exact hFOn.contDiffAt ((slabInterior T).isOpen.mem_nhds hy)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun he => hy (hKS (hts he))))
  have hKf := HasCompactSupport.of_support_subset_isCompact hK hSupp
  have hPull : EqOn (F ∘ flowLift X)
      (fun z => (M z*χ z.1) • φ z.2) S := by
    intro z hz
    change (M (flowLift Y (flowLift X z))*χ z.1) • φ (flowLift Y (flowLift X z)).2 = _
    rw [hXY z hz]
  refine ⟨F,hF,hKf,hts.trans hKS,?_⟩
  rintro ⟨t,a⟩ hz
  let x := flowLift X (t,a)
  have hm : Real.sqrt (lagrangianMass X ρ (t,a))*M (t,a) = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.2 (hw _ hz)).ne'
  have ht : t ∈ Ioo 0 T := hz.1
  have hW : HasDerivWithinAt (fun s => lagrangianMass X ρ (s,a))
      (γ x*lagrangianMass X ρ (t,a)) (Icc 0 T) t := hMass ⟨t,Ioo_subset_Icc_self ht⟩ a
  have hMder : HasDerivAt (fun s => M (s,a)) (-(γ x/2)*M (t,a)) t :=
    (inverseSqrtMass_hasDerivWithinAt_of_massRate hW (hw _ hz)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hPath : HasDerivAt (fun s => X (s,a)) (v x) t :=
    (hODE ⟨t,Ioo_subset_Icc_self ht⟩ a).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hLift : HasDerivAt (fun s => flowLift X (s,a)) (1,v x) t :=
    (hasDerivAt_id t).prodMk hPath
  have hDiff : HasFDerivAt F (fderiv ℝ F x) (flowLift X (t,a)) :=
    ((hF.differentiable one_ne_zero) x).hasFDerivAt
  have hDf : HasDerivAt (fun s => F (flowLift X (s,a))) (materialDerivative v F x) t := by
    change HasDerivAt (F ∘ fun s : ℝ => flowLift X (s,a)) (fderiv ℝ F x (1,v x)) t
    exact hDiff.comp_hasDerivAt t hLift
  have hChi := (χ.contDiff.differentiable (by simp) t).hasDerivAt
  have hDp := (hMder.mul hChi).smul_const (φ a)
  have hDer : materialDerivative v F x = ((-(γ x/2)*M (t,a))*χ t+
      M (t,a)*deriv (χ : ℝ → ℝ) t) • φ a := by
    apply hDf.unique
    apply hDp.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hPull (show (s,a) ∈ S from ⟨hs,mem_univ a⟩)
  refine ⟨?_,?_⟩
  · change Real.sqrt (lagrangianMass X ρ (t,a)) • F x = χ t • φ a
    rw [show F x = (M (t,a)*χ t) • φ a from hPull hz,smul_smul,← mul_assoc,hm,one_mul]
  · change Real.sqrt (lagrangianMass X ρ (t,a)) •
      (materialDerivative v F x+(γ x/2) • F x) = _
    rw [hDer,show F x = (M (t,a)*χ t) • φ a from hPull hz,smul_smul,← add_smul,smul_smul]
    have hCancel : (-(γ x/2)*M (t,a))*χ t+
        M (t,a)*deriv (χ : ℝ → ℝ) t+(γ x/2)*(M (t,a)*χ t) =
        M (t,a)*deriv (χ : ℝ → ℝ) t := by ring
    rw [hCancel,← mul_assoc,hm,one_mul]

end ChaplyginBlowup.Acoustic
