import ChaplyginBlowup.AcousticMomentumEstimate
import ChaplyginBlowup.AcousticClosure

/-! The mixed source estimate for smooth acoustic solutions with compact spatial support. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

/-- Constants depend only on the two sound-speed bounds and the subsonic ratio.
This is the smooth spatially compact case of the mixed-source estimate. -/
theorem smooth_mixed_estimate {cMin cMax ν : ℝ} (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {a T : ℝ}, a ≤ T →
      ∀ {c p ψ f g G H : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ},
      CompactAcousticOn (Icc a T) c p ψ (f+g) (G+H) v →
      (∀ t ∈ Icc a T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ t ∈ Icc a T, ∀ x, v (t,-x) = -v (t,x)) →
      (∀ t ∈ Icc a T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ t ∈ Icc a T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      (∀ t ∈ Icc a T, Differentiable ℝ (fun x => f (t,x))) →
      (∀ t ∈ Icc a T, Differentiable ℝ (fun x => g (t,x))) →
      (Variables.ofFields G f).Sobolev (volume.restrict (Icc a T)) →
      (Variables.ofFields H g).Sobolev (volume.restrict (Icc a T)) →
      let τ := volume.restrict (Icc a T)
      let U := Variables.ofFields p ψ
      (⨆ t : Icc a T, kineticL2 p ψ t) + localEnergy τ U.size ≤
        ENNReal.ofReal C*(kineticL2 p ψ a + (ordinaryNorm τ (Variables.ofFields G f).kinetic+
          sourceNorm τ (Variables.ofFields H g).kinetic)) := by
  have hmax := h₀.trans_le h₁
  obtain ⟨k,K,hk,hK,hco⟩ := integrated_energy_constants h₀ h₁ hν hsub
  let E := (cMin^2)⁻¹+3*cMax^2+1
  let A := 3*cMax^2+2*(cMin^2)⁻¹+3*(Real.pi/2)+1
  let M := 4/min (cMin^3) cMax⁻¹
  let W := workConstant cMin cMax
  have epos : 0 ≤ E := by dsimp [E]; positivity
  have apos : 0 ≤ A := by dsimp [A]; positivity
  have mpos : 0 ≤ M := by dsimp [M]; positivity
  have wpos : 0 ≤ W := by dsimp [W,workConstant]; positivity
  obtain ⟨δ,C,hδ,hC,absorb⟩ := combine_energy_bounds hk hK.le (E := 2*E) (R := 2*A) (W := 9*W)
    (M := M+2*cMax) (by positivity) (by positivity) (by positivity) (by positivity)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro a T hT c p ψ f g G H v B h hc ho ht hd hm hn small hf hg hF hH τ U
  let N := ⨆ t : Icc a T, kineticL2 p ψ t
  let L := localEnergy τ U.size
  let i := kineticL2 p ψ a
  let u := ordinaryNorm τ (Variables.ofFields G f).kinetic
  let w := sourceNorm τ (Variables.ofFields H g).kinetic
  let η := eLpNorm B 1 (volume.restrict (Ioi 0))
  change N+L ≤ ENNReal.ofReal C*(i+(u+w))
  have cpos : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  by_cases fu : u = ⊤
  · rw [fu,top_add,add_top,ENNReal.mul_top cpos]; exact le_top
  by_cases fw : w = ⊤
  · rw [fw,add_top,add_top,ENNReal.mul_top cpos]; exact le_top
  have fn : N ≠ ⊤ := (h.finite_kinetic a T).ne
  have fl : L ≠ ⊤ := (h.finite_localEnergy a T).ne
  have fi : i ≠ ⊤ := ne_top_of_le_ne_top fn (le_iSup (fun t : Icc a T => kineticL2 p ψ t) ⟨a,left_mem_Icc.mpr hT⟩)
  have fη : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top small
  have hdelt : η.toReal ≤ δ := by simpa [ENNReal.toReal_ofReal hδ.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top small
  have hs (t : ℝ) (hy : t ∈ Icc a T) (x : Space) : cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ c (t,x) := by
    obtain ⟨lower,upper,speed⟩ := hc t hy x
    exact ⟨lower,upper,speed.trans (by simpa using mul_le_mul_of_nonneg_right hsub.le (h₀.trans_le lower).le)⟩
  have hpeak : ENNReal.ofReal k*N^2 ≤ ⨆ t : Icc a T, ENNReal.ofReal (totalEnergy c p ψ v t) := by
    dsimp only [N]
    rw [supremum_square,ENNReal.mul_iSup]
    exact iSup_mono (fun t => (hco h t (hc t t.property)).1)
  have hint := h.energy_window h₀ hs ht hm hn hf hg hF hH
  have ini := (hco h a (hc a (left_mem_Icc.mpr hT))).2
  have Hn : ENNReal.ofReal k*N^2 ≤ ENNReal.ofReal K*i^2+
      (ENNReal.ofReal E*(2*η*L^2)+9*ENNReal.ofReal W*(N*u+L*w)) :=
    hpeak.trans (hint.trans (add_le_add_left ini _))
  have hq : U.q = spatialGradient ψ :=
    funext (fun z => (spatialGradient_slice (h.potential.differentiable (by simp) z)).symm)
  have mq : Measurable U.q := hq ▸ (smooth_spatialGradient h.potential).continuous.measurable
  have geom := localEnergy_sq_le_window a T h₀ h₁ c U (fun t ht' x => ⟨(hc t ht' x).1,(hc t ht' x).2.1⟩)
    h.sound.continuous.measurable h.pressure.continuous.measurable mq h.potential.continuous.measurable
  have mom := h.mixed_positiveMass hT h₀ hs ho hd hm hn hf hg hF hH
  have Hl : L^2 ≤ (ENNReal.ofReal M+2*ENNReal.ofReal cMax)*(6*N^2+
      (ENNReal.ofReal A*(2*η*L^2)+9*ENNReal.ofReal W*(N*u+L*w))) := geom.trans (mul_le_mul_right mom _)
  have en := ENNReal.toReal_mono (by finiteness) Hn
  have el := ENNReal.toReal_mono (by finiteness) Hl
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hk.le,ENNReal.toReal_ofReal hK.le,ENNReal.toReal_ofReal epos,ENNReal.toReal_ofReal wpos,
    ENNReal.toReal_ofReal apos,ENNReal.toReal_ofReal mpos,ENNReal.toReal_ofReal hmax.le] at en el
  have realBound := absorb (n := N.toReal) (l := L.toReal) (i := i.toReal) (u := u.toReal) (w := w.toReal)
    (η := η.toReal) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hdelt
    (by nlinarith only [en]) (by nlinarith only [el])
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simpa (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le] using realBound

end ChaplyginBlowup.Acoustic
