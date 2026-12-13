import ChaplyginBlowup.SeedDifferentiatedScalarProfile

/-! Adding the angle-independent mean to a periodic profile on a closed
physical time interval. Its contribution occurs exactly at angular order zero. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem profileMixedJet_add_mean {T : ℝ} (hT : 0 < T) {U A : SpaceTime × ℝ → E}
    {L : SpaceTime → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ U Ω → ContDiffOn ℝ ∞ A Ω → ContDiffOn ℝ ∞ L S →
    (∀ z ∈ S, ∀ θ, U (z,θ) = L z+A (z,θ)) →
    ∀ (t : Icc (0:ℝ) T) i j (l : List (Fin 3)) (y : Space × ℝ),
      profileMixedJet T U t i j l y = profileMixedJet T A t i j l y +
        if j = 0 then orderedDerivative (l.map axis) (fun x => orderedDerivativeWithin S
          (List.replicate i ((1,0):SpaceTime)) L (t,x)) y.1 else 0 := by
  intro S Ω sU sA sL h t i j l y
  obtain ⟨x,θ⟩ := y
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have here (x : Space) : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
  have read (F : SpaceTime × ℝ → E) (sF : ContDiffOn ℝ ∞ F Ω) (j : ℕ) :=
    congrFun (physical_profile_fixed_angle_word hT t i j θ l sF) x
  rw [read U sU j, read A sA j]
  let d := List.replicate i ((1,0):SpaceTime)
  by_cases hj : j = 0
  · subst j
    simp only [ite_true,List.replicate_zero,orderedDerivativeWithin]
    let a := fun z : SpaceTime => A (z,θ)
    have sa : ContDiffOn ℝ ∞ a S := sA.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hz => ⟨hz,mem_univ θ⟩)
    have turn (y : Space) : orderedDerivativeWithin S d (fun z => U (z,θ)) (t,y) =
      orderedDerivativeWithin S d L (t,y)+orderedDerivativeWithin S d a (t,y) :=
      (orderedDerivativeWithin_congr_eqOn (show EqOn (fun z => U (z,θ)) (L+a) S from
        fun z hz => h z hz θ) d (here y)).trans (orderedDerivativeWithin_add_eq hs sL sa d (here y))
    have slice {g : SpaceTime → E} (sg : ContDiffOn ℝ ∞ g S) :
        ContDiffOn ℝ ∞ (fun y : Space => orderedDerivativeWithin S d g (t,y)) univ :=
      (orderedDerivativeWithin_contDiffOn hs sg d).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => here y)
    rw [funext turn,orderedDerivative_add isOpen_univ (l.map axis) (slice sL) (slice sa) (mem_univ x)]
    exact add_comm _ _
  · rw [if_neg hj,add_zero]
    have hj' := Nat.pos_of_ne_zero hj
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    have angle : EqOn (fun z => orderedDerivativeWithin Ω α U (z,θ))
        (fun z => orderedDerivativeWithin Ω α A (z,θ)) S := by
      intro z hz
      dsimp only [Ω,α]
      rw [closedProfile_angleJet_eq_iteratedDeriv hs sU j hz θ,closedProfile_angleJet_eq_iteratedDeriv hs sA j hz θ,
        funext (h z hz),iteratedDeriv_const_add hj']
    have turn := funext fun y : Space => orderedDerivativeWithin_congr_eqOn angle d (here y)
    exact congrArg (fun g => orderedDerivative (l.map axis) g x) turn

omit [NormedSpace ℝ E] in
theorem ProfileMixedBounds.add {U V : Space × ℝ → E} {B C : ℝ}
    (hu : ProfileMixedBounds U B) (hv : ProfileMixedBounds V C) : ProfileMixedBounds (U+V) (B+C) := by
  refine ⟨fun y => (norm_add_le _ _).trans (add_le_add (hu.1 y) (hv.1 y)),?_,hu.2.2.1.add hv.2.2.1,?_⟩
  · intro θ
    obtain ⟨u,bu⟩ := hu.2.1 θ
    obtain ⟨v,bv⟩ := hv.2.1 θ
    exact ⟨u.add v,(lpNorm_add_le u (by norm_num)).trans (add_le_add bu bv)⟩
  · refine (lpNorm_add_le hu.2.2.1 (by norm_num)).trans ?_
    simpa only [mul_add] using add_le_add hu.2.2.2 hv.2.2.2

omit [NormedSpace ℝ E] in
theorem ProfileMixedBounds.of_spatial [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : Space → E} {B : ℝ} (hf : Continuous f) (hB : 0 ≤ B) (sup : ∀ x, ‖f x‖ ≤ B)
    (mem : MemLp f 2 volume) (norm : lpNorm f 2 volume ≤ B) :
    ProfileMixedBounds (fun y : Space × ℝ => f y.1) B := by
  exact ⟨fun y => sup y.1,fun _ => ⟨mem,norm⟩,periodCylinder_l2_of_spatial_slices
    (hf.comp continuous_fst) period_pos.le hB (fun _ _ => ⟨mem,norm⟩)⟩

theorem exists_seed_sum_word_exponent {C E : ℝ} (hc : 0 ≤ C) (he : 0 ≤ E) (k q : ℕ) :
    ∃ r : ℕ, ∀ X ≥ 2, ∀ n : ℕ,
      X^(q*(n+1))+(E*(1+C*X^k)^3)^(n+1) ≤ X^(r*(n+1)) := by
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (E*(1+C)^3) (by norm_num : (1:ℝ) < 2)
  let d := max q (s+k*3)
  refine ⟨d+1,?_⟩
  intro X hX n
  have x₁ := one_le_two.trans hX
  have x₀ := zero_le_one.trans x₁
  have base := one_le_pow₀ x₁ (n := k)
  have val : 1+C*X^k ≤ (1+C)*X^k := by rw [add_mul,one_mul]; linarith only [base]
  have mag : E*(1+C*X^k)^3 ≤ X^d := calc
    _ ≤ E*((1+C)*X^k)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) val 3) he
    _ = (E*(1+C)^3)*(X^k)^3 := by rw [mul_pow]; ring
    _ ≤ X^s*(X^k)^3 := mul_le_mul_of_nonneg_right (hs.le.trans (pow_le_pow_left₀ (by norm_num) hX _)) (by positivity)
    _ = X^(s+k*3) := by rw [pow_add,pow_mul]
    _ ≤ _ := pow_le_pow_right₀ x₁ (le_max_right _ _)
  have both := add_le_add (pow_le_pow_right₀ x₁ (Nat.mul_le_mul_right (n+1) (le_max_left q (s+k*3))))
    (pow_le_pow_left₀ (by positivity : 0 ≤ E*(1+C*X^k)^3) mag (n+1))
  rw [← pow_mul] at both
  have two : 2 ≤ X^(n+1) := hX.trans (by simpa only [pow_one] using pow_le_pow_right₀ x₁ (by omega : 1 ≤ n+1))
  calc
    _ ≤ X^(d*(n+1))+X^(d*(n+1)) := both
    _ = X^(d*(n+1))*2 := by ring
    _ ≤ X^(d*(n+1))*X^(n+1) := mul_le_mul_of_nonneg_left two (pow_nonneg x₀ _)
    _ = _ := by
      have ex : (d+1)*(n+1) = d*(n+1)+(n+1) := by rw [Nat.add_mul,Nat.one_mul]
      rw [ex,pow_add X (d*(n+1)) (n+1)]

end ChaplyginBlowup.Seed
