import ChaplyginBlowup.OuterSeedStrengthFromSecondAngularJet
import ChaplyginBlowup.SoundProfileHessian
import ChaplyginBlowup.SeedPolynomialScaleArithmetic
import ChaplyginBlowup.CoordinateJetNorm
import ChaplyginBlowup.SpatialWeakOrderedProduct

/-! The non-leading Hessian of the second oscillatory sound has an inverse
frequency. Its coefficient and both actual spatial derivatives are read off
the second angular jet of the same completed profile. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Sobolev

theorem seed_scalar_hessian_le_second_derivative {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Space) :
    ‖fderiv ℝ (gradient f) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  let L := (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hf' := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have eq : fderiv ℝ (gradient f) x = L.comp (fderiv ℝ (fderiv ℝ f) x) :=
    (L.hasFDerivAt.comp x hf'.hasFDerivAt).fderiv
  rw [eq,← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
  apply opNorm_le_bound _ (norm_nonneg _)
  intro h
  rw [comp_apply]
  exact ((toDual ℝ Space).symm.norm_map _).le.trans ((fderiv ℝ (fderiv ℝ f) x).le_opNorm h)

theorem PreparedFiniteSeedHistory.second_sound_coefficient_norm_jets
    {X τ μ speed A Q At Qt B R P r M Mt : ℝ} {N q b : ℕ}
    {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
    {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (hist : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K)
    (hx : 2 ≤ X) (ht : 0 < τ/μ) (hN : 2 ≤ N)
    (grades : CompletedProfileMixedGrades (τ/μ) X μ b q (V 2)) (t : Icc (0:ℝ) (τ/μ)) :
    let s (y : Space) := 2*⟪m (t,y),fderiv ℝ (w.v t) y (a (t,y))⟫_ℝ/
          ((w.ρ t y)⁻¹*‖m (t,y)‖^2)
    ContDiff ℝ ∞ s ∧ ∀ (n : ℕ) (x : Space), ‖iteratedFDeriv ℝ n s x‖ ≤
      (3:ℝ)^n*(μ^2*(X^(q*(n+2+1))*((n+2).factorial:ℝ)^2)) := by
  intro s
  have xp := zero_lt_two.trans_le hx
  have nu₁ : angularWidth X ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_two.trans hx))
  let S := Icc (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
  have data := hist
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,dens,_⟩,_,_,_,sw,_,sm,sa,_,_,geo,_⟩ := data
  have slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : SpaceTime → E}
      (h : ContDiffOn ℝ ∞ u S) : ContDiff ℝ ∞ (fun y : Space => u (t,y)) :=
    contDiffOn_univ.mp (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
  have here (y : Space) : ((t:ℝ),y) ∈ S := ⟨t.property,mem_univ _⟩
  have hv : ContDiff ℝ ∞ (w.v t) := slice sw.fst
  have smooth : ContDiff ℝ ∞ s := ((contDiff_const.mul
    ((slice sm).inner ℝ ((hv.fderiv_right (by simp)).clm_apply (slice sa))))).div
      ((slice sw.snd).mul ((slice sm).norm_sq ℝ))
      (fun y => mul_ne_zero (inv_ne_zero (ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le (dens t y).1)))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (geo _ (here y)).2.1)))
  refine ⟨smooth,?_⟩
  intro n x
  have proof : ‖iteratedFDeriv ℝ n s x‖ ≤ (3:ℝ)^n*(μ^2*(X^(q*(n+2+1))*((n+2).factorial:ℝ)^2)) := by
    apply (norm_iteratedFDeriv_le_sum_coordinateJets smooth n x).trans
    calc
      _ ≤ ∑ _w : Fin n → Fin 3, μ^2*(X^(q*(n+2+1))*((n+2).factorial:ℝ)^2) := by
        apply Finset.sum_le_sum
        intro w _
        have term := (hist.second_sound_strength_spatial_words hx hN ht grades t (List.ofFn w) x).2
        have nonneg : 0 ≤ μ^2*(X^(q*(n+2+1))*((n+2).factorial:ℝ)^2) := by positivity
        rw [List.length_ofFn] at term
        exact term.trans (mul_le_of_le_one_left nonneg nu₁)
      _ = _ := by simp [Fintype.card_pi]
  exact proof

theorem PreparedFiniteSeedHistory.second_sound_remainder_frequency_bound
    {speed A Q At Qt B R P r M Mt : ℝ} (q : ℕ) :
    ∃ k : ℕ, ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ/μ → 1 ≤ freq →
    ∀ {N : ℕ}, 2 ≤ N → ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    ∀ {b : ℕ}, CompletedProfileMixedGrades (τ/μ) X μ b q (V 2) →
    ∀ (t : Icc (0:ℝ) (τ/μ)) (x : Space),
      let phase (y : Space) := φ (t,y)
      let g := normalizedPrimitive period (profile (angularWidth X))
      let s (y : Space) := 2*⟪m (t,y),fderiv ℝ (w.v t) y (a (t,y))⟫_ℝ/
          ((w.ρ t y)⁻¹*‖m (t,y)‖^2)
      ‖secondSoundProfileHessianRemainder freq s phase g x‖ ≤ μ^2*X^k/freq := by
  obtain ⟨G,g₁,Gjets⟩ := exists_normalizedPrimitive_profile_Gevrey
  obtain ⟨F,_,Fjets⟩ := exists_profile_constant
  let cost := F*(2*108*B+4*(3*B*R))+G*5184
  obtain ⟨k,hk⟩ := (HasSeedScalePowerBound.const cost).mul (HasSeedScalePowerBound.coordinate.pow (5*q))
  refine ⟨k,?_⟩
  intro X τ μ freq hx ht hf N hN w φ m a P₂ V K hist b grades t x phase g s
  have xp := zero_lt_two.trans_le hx
  have x1 := one_le_two.trans hx
  have fp := zero_lt_one.trans_le hf
  let ν := angularWidth X
  have nu : 0 < ν := inv_pos.mpr (pow_pos xp _)
  have nu₁ : ν ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ x1)
  let S := Icc (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
  have copy := hist
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,geo,_,_,_,_,_,_,_,_,_,normals,_⟩ := copy
  have here (y : Space) : ((t:ℝ),y) ∈ S := ⟨t.property,mem_univ _⟩
  obtain ⟨smooth,jets⟩ := hist.second_sound_coefficient_norm_jets hx ht hN grades t
  have all (n : ℕ) := jets n x
  let Z := μ^2*X^(5*q)
  have low {n : ℕ} (h : n ≤ 2) : μ^2*X^(q*(n+2+1)) ≤ Z :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 (by nlinarith only [Nat.mul_le_mul_left q h])) (sq_nonneg μ)
  have clean (n : ℕ) (hn : n ≤ 2) : ‖iteratedFDeriv ℝ n s x‖ ≤ ((3:ℝ)^n*((n+2).factorial:ℝ)^2)*Z :=
    (all n).trans ((by ring : (3:ℝ)^n*(μ^2*(X^(q*(n+2+1))*((n+2).factorial:ℝ)^2)) =
      ((3:ℝ)^n*((n+2).factorial:ℝ)^2)*(μ^2*X^(q*(n+2+1)))).le.trans (mul_le_mul_of_nonneg_left (low hn) (by positivity)))
  have s₀ : |s x| ≤ 4*Z := by
    rw [← Real.norm_eq_abs,← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    have c := clean 0 (by decide)
    rw [show (3:ℝ)^0*(((0:ℕ)+2).factorial:ℝ)^2 = 4 by norm_num [Nat.factorial]] at c
    exact c
  have s₁ : ‖gradient s x‖ ≤ 108*Z := by
    rw [gradient,LinearIsometryEquiv.norm_map,← norm_iteratedFDeriv_one]
    have c := clean 1 (by decide)
    rw [show (3:ℝ)^1*(((1:ℕ)+2).factorial:ℝ)^2 = 108 by norm_num [Nat.factorial]] at c
    exact c
  have s₂ : ‖fderiv ℝ (gradient s) x‖ ≤ 5184*Z := by
    apply (seed_scalar_hessian_le_second_derivative smooth x).trans
    have c := clean 2 le_rfl
    rw [show (3:ℝ)^2*(((2:ℕ)+2).factorial:ℝ)^2 = 5184 by norm_num [Nat.factorial]] at c
    exact c
  have grad : gradient phase = fun y => m (t,y) := funext fun y => (geo _ (here y)).1.symm
  have phi₁ : ‖gradient phase x‖ ≤ B := by rw [grad]; simpa [orderedDerivative] using (normals t).1 [] x
  have phi₂ : ‖fderiv ℝ (gradient phase) x‖ ≤ 3*B*R := by
    rw [grad]
    apply (opNorm_le_sum_axis _).trans
    calc
      _ ≤ ∑ _i : Fin 3, B*R := Finset.sum_le_sum (fun i _ => by simpa [orderedDerivative,directional] using (normals t).1 [i] x)
      _ = _ := by simp; ring
  have gf : |scalarPhaseEval freq phase g x| ≤ G := by
    simpa [scalarPhaseEval] using (Gjets ν nu nu₁).2.2 0 (freq*phase x)
  have g'f : |scalarPhaseEval freq phase (deriv g) x| ≤ F := by
    have dg : deriv g = profile ν := funext fun θ => (normalizedPrimitive_hasDerivAt period
      (profile_smooth nu nu₁).continuous θ).deriv
    rw [dg]
    simpa [scalarPhaseEval] using Fjets ν nu nu₁ 0 (freq*phase x)
  have g₀ := (abs_nonneg _).trans gf
  have F₀ := (abs_nonneg _).trans g'f
  have B₀ := (norm_nonneg _).trans phi₁
  have BR₀ := (norm_nonneg _).trans phi₂
  have Z₀ : 0 ≤ Z := mul_nonneg (sq_nonneg _) (pow_nonneg xp.le _)
  have dec : |scalarPhaseEval freq phase g x| /freq^2 ≤ G/freq := by
    apply (div_le_div_of_nonneg_right gf (sq_nonneg _)).trans
    exact div_le_div_of_nonneg_left g₀ fp (by nlinarith only [mul_le_mul_of_nonneg_left hf fp.le])
  calc
    _ ≤ _ := norm_secondSoundProfileHessianRemainder_le fp s phase g x
    _ ≤ (F/freq)*(2*(108*Z)*B+(4*Z)*(3*B*R))+(G/freq)*(5184*Z) := by gcongr
    _ = μ^2*(cost*X^(5*q))/freq := by dsimp only [Z,cost]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hk X hx)) (sq_nonneg _)) fp.le

end ChaplyginBlowup.Seed
