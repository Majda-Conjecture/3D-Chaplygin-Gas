import ChaplyginBlowup.SoundProfileResidualJets
import ChaplyginBlowup.PhaseGraphTimeDerivatives

/-! The actual source of each profile order is smooth and periodic
because it is formed from the preceding profiles and the current
mean and transverse pieces. -/

noncomputable section

open Set Filter Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

theorem soundProfileCoefficient_periodic {p : ℝ} {O : Set SpaceTime} (hO : IsOpen O)
    (N k : ℕ) (Z : SpaceTime → SoundState) (φ : SpaceTime → ℝ) {V : ℕ → SoundProfile}
    (hV : ∀ j ∈ Finset.Icc 1 N, ∀ z ∈ O, Function.Periodic (fun θ => V j (z,θ)) p)
    {z : SpaceTime} (hz : z ∈ O) :
    Function.Periodic (fun θ => soundProfileCoefficient N k Z φ V (z,θ)) p := by
  intro θ
  have hv (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : V j (z,θ+p) = V j (z,θ) := hV j hj z hz θ
  have hd (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      fderiv ℝ (V j) (z,θ+p) = fderiv ℝ (V j) (z,θ) := fderiv_spacetimeAngle_periodic hO (hV j hj) hz θ
  have hPair {ℓ : ℕ} {ij : ℕ × ℕ} (hi : ij ∈ profileLevelPairs 1 N ℓ) :
      ij.1 ∈ Finset.Icc 1 N ∧ ij.2 ∈ Finset.Icc 1 N := mem_product.mp (mem_filter.mp hi).1
  change soundProfileCoefficient N k Z φ V (z,θ+p) = soundProfileCoefficient N k Z φ V (z,θ)
  unfold soundProfileCoefficient profileResidualCoefficient
  apply congrArg₂ (·+·)
  · apply congrArg₂ (·+·)
    · apply congrArg₂ (·+·)
      · apply sum_congr rfl
        intro j hj
        have hj' := (mem_filter.mp hj).1
        simp only [profileLinearized,profileSlowJet,hv j hj',hd j hj']
      · apply sum_congr rfl
        intro j hj
        simp only [profileFastJet,hd j (mem_filter.mp hj).1]
    · apply sum_congr rfl
      intro ij hij
      simp only [profileSlowJet,hv _ (hPair hij).1,hd _ (hPair hij).2]
  · apply sum_congr rfl
    intro ij hij
    simp only [profileFastJet,hv _ (hPair hij).1,hd _ (hPair hij).2]

set_option maxHeartbeats 12000000 in
theorem soundProfileOrderForcing_regular {p : ℝ} {O : Set SpaceTime} (hO : IsOpen O)
    {n : ℕ} (hn : 1 ≤ n) {Z : SpaceTime → SoundState} {m : SpaceTime → Space}
    {V : ℕ → SoundProfile} {S : SoundProfile}
    (hZ : ContDiffOn ℝ ∞ Z O) (hm : ContDiffOn ℝ ∞ m O) :
    let Ω := O ×ˢ (univ : Set ℝ)
    let G (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w +
      (⟪m w.1,(S w).fst⟫ • (profileAngleDerivative (V 1) w).fst,0)
    let F (w : SpaceTime × ℝ) := profileLinearized Z (V n) w+G w
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω) →
    (∀ j ∈ Finset.Icc 1 n, ∀ z ∈ O, Function.Periodic (fun θ => V j (z,θ)) p) →
    ContDiffOn ℝ ∞ S Ω → (∀ z ∈ O, Function.Periodic (fun θ => S (z,θ)) p) →
    ContDiffOn ℝ ∞ G Ω ∧ ContDiffOn ℝ ∞ F Ω ∧
      ∀ z ∈ O, Function.Periodic (fun θ => F (z,θ)) p := by
  intro Ω G F hV hPer hS hSper
  have hΩ : IsOpen Ω := hO.prod isOpen_univ
  have hfst : MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω O := fun _ h => h.1
  have hM := hm.comp contDiff_fst.contDiffOn hfst
  have hFirst : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl,hn⟩
  have hLast : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn,le_rfl⟩
  have hd (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (fderiv ℝ (V j)) Ω :=
    (hV j hj).fderiv_of_isOpen hΩ (m := ∞) (by simp)
  have hSlow (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (profileSlowJet (V j)) Ω :=
    (hd j hj).clm_comp contDiffOn_const
  have hAngle (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (profileAngleDerivative (V j)) Ω :=
    (hd j hj).clm_apply contDiffOn_const
  have hPair {a b : ℕ} (ha : 1 ≤ a) {ij : ℕ × ℕ} (hi : ij ∈ profileLevelPairs a (n-1) b) :
      ij.1 ∈ Finset.Icc 1 n ∧ ij.2 ∈ Finset.Icc 1 n := by
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hi).1
    exact ⟨Finset.mem_Icc.mpr ⟨ha.trans (Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans (Nat.sub_le _ _)⟩,
      Finset.mem_Icc.mpr ⟨ha.trans (Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2.trans (Nat.sub_le _ _)⟩⟩
  have hKnown : ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ => profileKnownForce n (m w.1) V w) Ω := by
    unfold profileKnownForce
    apply ContDiffOn.add
    · apply ContDiffOn.sum
      intro ij hij
      exact soundSpace_contDiffOn (hV ij.1 (hPair le_rfl hij).1) (hSlow ij.2 (hPair le_rfl hij).2)
    · apply ContDiffOn.sum
      intro ij hij
      have hP := hV ij.1 (hPair (by decide) hij).1
      have hA := hAngle ij.2 (hPair (by decide) hij).2
      have hEx : ContDiffOn ℝ ∞ (fun w => soundExchange (m w.1) (profileAngleDerivative (V ij.2) w)) Ω :=
        (hA.snd.smul hM).prodMk (hM.inner ℝ hA.fst)
      unfold profileFastProduct
      exact ((hM.inner ℝ hP.fst).smul hA).sub (hP.snd.smul hEx)
  have hG : ContDiffOn ℝ ∞ G Ω :=
    hKnown.add (((hM.inner ℝ hS.fst).smul (hAngle 1 hFirst).fst).prodMk contDiffOn_const)
  have hZc := hZ.comp contDiff_fst.contDiffOn hfst
  have hZJ := (hZ.fderiv_of_isOpen hO (m := ∞) (by simp)).comp contDiff_fst.contDiffOn hfst
  have hLin : ContDiffOn ℝ ∞ (profileLinearized Z (V n)) Ω := by
    unfold profileLinearized soundJetResidual
    exact (((hSlow n hLast).clm_apply contDiffOn_const).add
      (soundSpace_contDiffOn hZc (hSlow n hLast))).add (soundSpace_contDiffOn (hV n hLast) hZJ)
  refine ⟨hG,hLin.add hG,?_⟩
  intro z hz θ
  have hv (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : V j (z,θ+p) = V j (z,θ) := hPer j hj z hz θ
  have ha (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : profileAngleDerivative (V j) (z,θ+p) = profileAngleDerivative (V j) (z,θ) := by
    unfold profileAngleDerivative
    rw [fderiv_spacetimeAngle_periodic hO (hPer j hj) hz θ]
  have hs (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : profileSlowJet (V j) (z,θ+p) = profileSlowJet (V j) (z,θ) := by
    unfold profileSlowJet
    rw [fderiv_spacetimeAngle_periodic hO (hPer j hj) hz θ]
  have hgShift : profileKnownForce n (m z) V (z,θ+p) = profileKnownForce n (m z) V (z,θ) := by
    unfold profileKnownForce
    congr 1
    · exact sum_congr rfl (fun ij hi => by rw [hv _ (hPair le_rfl hi).1,hs _ (hPair le_rfl hi).2])
    · exact sum_congr rfl (fun ij hi => by rw [hv _ (hPair (by decide) hi).1,ha _ (hPair (by decide) hi).2])
  change F (z,θ+p) = F (z,θ)
  simp only [F,G,profileLinearized,hs n hLast,hv n hLast,hgShift,hSper z hz θ,ha 1 hFirst]

end ChaplyginBlowup.Acoustic
