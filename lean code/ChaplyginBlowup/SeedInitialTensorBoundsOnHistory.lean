import ChaplyginBlowup.SeedInitialTensorFromPhysicalGrades
import ChaplyginBlowup.SeedPhysicalProfileGrades
import ChaplyginBlowup.SeedActualFiniteProfileCone

/-! Velocity and sound Fourier input tensors at the initial endpoint of
the chosen finite history. The radius of its support at time zero is
two for every Mach number. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Angle Sobolev

theorem PreparedFiniteSeedHistory.initial_tensor_bounds_from_mixed_profiles (d q : ℕ) :
    ∃ p : ℕ, ∀ {X τ μ speed A Q At Qt B R P r M Mt : ℝ}, 2 ≤ X → 0 < τ → 0 < μ →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    (∀ j ∈ Finset.Icc 1 N, CompletedProfileMixedGrades (τ/μ) X μ 0 q (V j)) →
    let J (i : ℕ) := Finset.Icc i N
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) period))
    let F (j : ℕ) (y : Space × ℝ) := V j ((0,y.1),y.2)
    (∀ j ∈ J 1, ∀ (i : Fin 3) n, n ≤ d+1 →
      eLpNorm (iteratedFDeriv ℝ n (fun y => (F j y).fst i)) 2 ν ≤ ENNReal.ofReal (μ*X^p)) ∧
    (∀ j ∈ J 2, ∀ n ≤ d+1, (∀ y, ‖iteratedFDeriv ℝ n (fun y => (F j y).snd) y‖ ≤ μ^2*X^p) ∧
      eLpNorm (iteratedFDeriv ℝ n (fun y => (F j y).snd)) 2 ν ≤ ENNReal.ofReal (μ^2*X^p)) := by
  obtain ⟨v,velocity⟩ := initial_tensor_from_physical_grades (E := Space) (d+1) q
  obtain ⟨c,sound⟩ := initial_tensor_from_physical_grades (E := ℝ) (d+1) q
  let p := max v c
  refine ⟨p,?_⟩
  intro X τ μ speed A Q At Qt B R P r M Mt hX hτ hμ N w φ m a P₂ V K hist grades J ν F₀
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cone,_,reg,_⟩ := hist
  let T := τ/μ
  let I := Icc (0:ℝ) T
  let Ω := (I ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
  have t₀ : 0 < T := div_pos hτ hμ
  let z₀ : I := ⟨0,le_rfl,t₀.le⟩
  have x₁ := one_le_two.trans hX
  have off (j : ℕ) (hj : j ∈ J 1) (x : Space) (θ : ℝ) (hx : 2 < ‖x‖) : V j ((0,x),θ) = 0 :=
    cone j hj 0 z₀.property x (by simpa only [mul_zero,add_zero] using hx) θ
  have embed : ContDiff ℝ ∞ (fun y : Space × ℝ => (((0:ℝ),y.1),y.2)) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  constructor
  · intro j hj i n hn
    let F (y : Space × ℝ) := (V j ((0,y.1),y.2)).fst
    let L := (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
    have sv := (reg j hj).1.fst
    have sf : ContDiff ℝ ∞ F := contDiffOn_univ.mp (sv.comp embed.contDiffOn
      (fun y _ => ⟨⟨z₀.property,mem_univ _⟩,mem_univ _⟩))
    have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun y => by
      rw [one_mul]; exact PiLp.norm_apply_le y i)
    have test := velocity X hX t₀ hμ.le (fun e => (V j e).fst) sv
      (fun x θ hx => congrArg Prod.fst (off j hj x θ hx)) (fun a l y => by
        simpa [z₀,T] using ((grades j hj z₀ 0 le_rfl a l).1.1 y)) n hn
    have proj (y : Space × ℝ) : ‖iteratedFDeriv ℝ n (L ∘ F) y‖ ≤ ‖iteratedFDeriv ℝ n F y‖ := by
      rw [L.iteratedFDeriv_comp_left sf.contDiffAt (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)]
      exact (L.norm_compContinuousMultilinearMap_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
    change eLpNorm (iteratedFDeriv ℝ n (L ∘ F)) 2 ν ≤ _
    exact (eLpNorm_mono proj).trans (test.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x₁ (le_max_left v c)) hμ.le)))
  · intro j hj n hn
    have hj₁ : j ∈ J 1 := Finset.mem_Icc.mpr ⟨one_le_two.trans (Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2⟩
    have test := sound X hX t₀ (sq_nonneg μ) (fun e => (V j e).snd) (reg j hj₁).1.snd
      (fun x θ hx => congrArg Prod.snd (off j hj₁ x θ hx))
      (fun a l y => (grades j hj₁ z₀ 0 le_rfl a l).2.1 y) n hn
    have pay := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x₁ (le_max_right v c)) (sq_nonneg μ)
    exact ⟨fun y => (test.1 y).trans pay,test.2.trans (ENNReal.ofReal_le_ofReal pay)⟩

end ChaplyginBlowup.Seed
