import ChaplyginBlowup.AcousticFamilyMomentum
import ChaplyginBlowup.AcousticClosure

/-! For a finite family of smooth acoustic fields with compact spatial support, the smallness threshold and the estimate are independent of the number of components. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

variable {A : Type*} [Fintype A]

theorem finite_family_kinetic {I : Set ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {p ψ f G : A → SpaceTime → ℝ} (h : ∀ a, CompactAcousticOn I c (p a) (ψ a) (f a) (G a) v)
    (s T : ℝ) : (⨆ t : Icc s T, familyKineticL2 p ψ t) ≠ ⊤ := by
  let N (a : A) := ⨆ t : Icc s T, kineticL2 (p a) (ψ a) t
  have bound : (⨆ t : Icc s T, familyKineticL2 p ψ t)^2 ≤ ∑ a, (N a)^2 := by
    rw [supremum_square]
    apply iSup_le
    intro t
    rw [familyKineticL2_sq h]
    exact Finset.sum_le_sum fun a _ => ENNReal.pow_le_pow_left (le_iSup
      (fun r : Icc s T => kineticL2 (p a) (ψ a) r) t)
  have hf : (∑ a, (N a)^2) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun a _ => ENNReal.pow_ne_top ((h a).finite_kinetic s T).ne
  exact ((ENNReal.pow_ne_top_iff.mp (ne_top_of_le_ne_top hf bound)).resolve_right (by decide))

theorem finite_family_localEnergy {I : Set ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {p ψ f G : A → SpaceTime → ℝ} (h : ∀ a, CompactAcousticOn I c (p a) (ψ a) (f a) (G a) v)
    (s T : ℝ) :
    localEnergy (volume.restrict (Icc s T)) (componentNorm fun a => (Variables.ofFields (p a) (ψ a)).size) ≠ ⊤ := by
  let τ := volume.restrict (Icc s T)
  let u (a : A) := (Variables.ofFields (p a) (ψ a)).size
  have bound : (localEnergy τ (componentNorm u))^2 ≤ ∑ a, (localEnergy τ (u a))^2 := by
    change (⨆ j : ℤ, (weight j)⁻¹*shellL2 τ (componentNorm u) j)^2 ≤ _
    rw [supremum_square]
    apply iSup_le
    intro j
    have eq : (shellL2 τ (componentNorm u) j)^2 = ∑ a, (shellL2 τ (u a) j)^2 :=
      componentNorm_l2_sq _ u fun a => ((h a).sobolev_fields τ).size_meas.restrict
    rw [mul_pow, eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [← mul_pow]
    exact ENNReal.pow_le_pow_left (le_iSup (fun k : ℤ => (weight k)⁻¹*shellL2 τ (u a) k) j)
  have hf : (∑ a, (localEnergy τ (u a))^2) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun a _ => ENNReal.pow_ne_top ((h a).finite_localEnergy s T).ne
  exact ((ENNReal.pow_ne_top_iff.mp (ne_top_of_le_ne_top hf bound)).resolve_right (by decide))

set_option maxHeartbeats 700000 in
/-- The mixed estimate on one slab for a whole family of compact smooth
solutions to the acoustic system with a common background. -/
theorem smooth_family_mixed_estimate {cMin cMax ν : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {s T : ℝ}, s ≤ T →
      ∀ {c : SpaceTime → ℝ} {v : SpaceTime → Space} {p ψ f g G H : A → SpaceTime → ℝ} {B : ℝ → ℝ},
      (∀ a, CompactAcousticOn (Icc s T) c (p a) (ψ a) (f a+g a) (G a+H a) v) →
      (∀ t ∈ Icc s T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ t ∈ Icc s T, ∀ x, v (t,-x) = -v (t,x)) →
      (∀ t ∈ Icc s T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ t ∈ Icc s T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      (∀ a t, t ∈ Icc s T → Differentiable ℝ (fun x => f a (t,x))) →
      (∀ a t, t ∈ Icc s T → Differentiable ℝ (fun x => g a (t,x))) →
      (∀ a, (Variables.ofFields (G a) (f a)).Sobolev (volume.restrict (Icc s T))) →
      (∀ a, (Variables.ofFields (H a) (g a)).Sobolev (volume.restrict (Icc s T))) →
      let τ := volume.restrict (Icc s T)
      let U (a : A) := Variables.ofFields (p a) (ψ a)
      (⨆ t : Icc s T, familyKineticL2 p ψ t) + localEnergy τ (componentNorm fun a => (U a).size) ≤
        ENNReal.ofReal C*(familyKineticL2 p ψ s +
          (ordinaryNorm τ (componentNorm fun a => (Variables.ofFields (G a) (f a)).kinetic) +
            sourceNorm τ (componentNorm fun a => (Variables.ofFields (H a) (g a)).kinetic))) := by
  have hmax := h₀.trans_le h₁
  obtain ⟨k,K,hk,hK,hco⟩ := integrated_energy_constants h₀ h₁ hν hsub
  let E := (cMin^2)⁻¹+3*cMax^2+1
  let R := 3*cMax^2+2*(cMin^2)⁻¹+3*(Real.pi/2)+1
  let M := 4/min (cMin^3) cMax⁻¹
  let W := workConstant cMin cMax
  have epos : 0 ≤ E := by dsimp [E]; positivity
  have rpos : 0 ≤ R := by dsimp [R]; positivity
  have mpos : 0 ≤ M := by dsimp [M]; positivity
  have wpos : 0 ≤ W := by dsimp [W,workConstant]; positivity
  obtain ⟨δ,C,hδ,hC,absorb⟩ := combine_energy_bounds hk hK.le (E := 2*E) (R := 2*R) (W := 9*W)
    (M := M+2*cMax) (by positivity) (by positivity) (by positivity) (by positivity)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro A _ _ _ s T hT c v p ψ f g G H B h hc ho ht hd hm hn small hf hg hF hH τ U
  rcases isEmpty_or_nonempty A with emp | non
  · have hs : componentNorm (fun a => (U a).size) = 0 := by
      funext z
      simp [componentNorm]
    rw [hs]
    simp [familyKineticL2,componentNorm,localEnergy,shellL2]
  let N := ⨆ t : Icc s T, familyKineticL2 p ψ t
  let L := localEnergy τ (componentNorm fun a => (U a).size)
  let i := familyKineticL2 p ψ s
  let u := ordinaryNorm τ (componentNorm fun a => (Variables.ofFields (G a) (f a)).kinetic)
  let w := sourceNorm τ (componentNorm fun a => (Variables.ofFields (H a) (g a)).kinetic)
  let η := eLpNorm B 1 (volume.restrict (Ioi 0))
  change N+L ≤ ENNReal.ofReal C*(i+(u+w))
  have cpos : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  by_cases fu : u = ⊤
  · rw [fu,top_add,add_top,ENNReal.mul_top cpos]; exact le_top
  by_cases fw : w = ⊤
  · rw [fw,add_top,add_top,ENNReal.mul_top cpos]; exact le_top
  have fn : N ≠ ⊤ := finite_family_kinetic h s T
  have fl : L ≠ ⊤ := finite_family_localEnergy h s T
  have fi : i ≠ ⊤ := ne_top_of_le_ne_top fn
    (le_iSup (fun t : Icc s T => familyKineticL2 p ψ t) ⟨s,left_mem_Icc.mpr hT⟩)
  have fη : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top small
  have hdelt : η.toReal ≤ δ := by
    simpa [ENNReal.toReal_ofReal hδ.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top small
  have hs (t : ℝ) (hy : t ∈ Icc s T) (x : Space) : cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ c (t,x) := by
    obtain ⟨lower,upper,speed⟩ := hc t hy x
    exact ⟨lower,upper,speed.trans (by simpa using mul_le_mul_of_nonneg_right hsub.le (h₀.trans_le lower).le)⟩
  have hpeak : ENNReal.ofReal k*N^2 ≤ ⨆ t : Icc s T, ∑ a, ENNReal.ofReal (totalEnergy c (p a) (ψ a) v t) := by
    dsimp only [N]
    rw [supremum_square,ENNReal.mul_iSup]
    apply iSup_mono
    intro t
    rw [familyKineticL2_sq h, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => (hco (h a) t (hc t t.property)).1
  have ini : (∑ a, ENNReal.ofReal (totalEnergy c (p a) (ψ a) v s)) ≤ ENNReal.ofReal K*i^2 := by
    rw [show i = familyKineticL2 p ψ s from rfl, familyKineticL2_sq h, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => (hco (h a) s (hc s (left_mem_Icc.mpr hT))).2
  have hint := family_energy_window h₀ h hs ht hm hn hf hg hF hH
  have Hn : ENNReal.ofReal k*N^2 ≤ ENNReal.ofReal K*i^2+
      (ENNReal.ofReal E*(2*η*L^2)+9*ENNReal.ofReal W*(N*u+L*w)) :=
    hpeak.trans (hint.trans (add_le_add_left ini _))
  let a₀ : A := Classical.choice non
  have geom := family_localEnergy_sq_le_window s T h₀ h₁ c U
    (fun t ht' x => ⟨(hc t ht' x).1,(hc t ht' x).2.1⟩) (h a₀).sound.continuous.measurable
    (fun a => (h a).pressure.continuous.measurable) (fun a => (h a).continuous_spatial_gradient.measurable)
    (fun a => (h a).potential.continuous.measurable)
  have mom := family_mixed_positiveMass hT h₀ h hs ho hd hm hn hf hg hF hH
  have Hl : L^2 ≤ (ENNReal.ofReal M+2*ENNReal.ofReal cMax)*(6*N^2+
      (ENNReal.ofReal R*(2*η*L^2)+9*ENNReal.ofReal W*(N*u+L*w))) := geom.trans (mul_le_mul_right mom _)
  have en := ENNReal.toReal_mono (by finiteness) Hn
  have el := ENNReal.toReal_mono (by finiteness) Hl
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hk.le,ENNReal.toReal_ofReal hK.le,ENNReal.toReal_ofReal epos,ENNReal.toReal_ofReal wpos,
    ENNReal.toReal_ofReal rpos,ENNReal.toReal_ofReal mpos,ENNReal.toReal_ofReal hmax.le] at en el
  have realBound := absorb (n := N.toReal) (l := L.toReal) (i := i.toReal) (u := u.toReal) (w := w.toReal)
    (η := η.toReal) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hdelt
    (by nlinarith only [en]) (by nlinarith only [el])
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simpa (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le] using realBound

end ChaplyginBlowup.Acoustic
