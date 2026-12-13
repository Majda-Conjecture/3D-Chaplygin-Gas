import ChaplyginBlowup.SeedGevreySpatialLinear
import ChaplyginBlowup.SeedMeanSoundGradient
import ChaplyginBlowup.SeedMeanFibreHigherTime
import ChaplyginBlowup.OrderedPartitionCombinatorics

/-! Read the mean sound component in physical derivatives. The full mean
supplies its single undifferentiated L² norm; every nonempty spatial word
uses the vector gradient, including at the initial and final time. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Newtonian

theorem scalar_positive_words_of_gradient {f : Space → ℝ} (sf : ContDiff ℝ ∞ f) {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (rate : SpatialGevreyL2 (gradient f) B R) :
    ∀ l : List (Fin 3), l ≠ [] →
      let D := orderedDerivative (l.map axis) f
      MemLp D 2 volume ∧ lpNorm D 2 volume ≤ B*(1+R)^l.length*(l.length.factorial:ℝ)^2 := by
  intro l hl
  rcases List.eq_nil_or_concat' l with rfl | ⟨e,a,rfl⟩
  · exact (hl rfl).elim
  let Q := (EuclideanSpace.proj a : Space →L[ℝ] ℝ)
  have hQ : ‖Q‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro y
    change ‖y a‖ ≤ 1*‖y‖
    rw [one_mul]
    exact PiLp.norm_apply_le y a
  have grad : directional (axis a) f = Q ∘ gradient f := by
    funext x
    change fderiv ℝ f x (axis a) = _
    rw [← inner_gradient_left,inner_axis]
    rfl
  have full := rate.postcomp (smooth_gradient sf) Q
  have eq : orderedDerivative ((e++[a]).map axis) f = orderedDerivative (e.map axis) (Q ∘ gradient f) := by
    rw [List.map_append,List.map_singleton,orderedDerivative_append_eq,← grad]
    rfl
  dsimp only
  rw [eq]
  obtain ⟨mem,bound⟩ := full e
  refine ⟨mem,bound.trans ?_⟩
  have one : 1 ≤ 1+R := le_add_of_nonneg_right hR
  have grow := (pow_le_pow_left₀ hR (le_add_of_nonneg_left zero_le_one) e.length).trans
    (pow_le_pow_right₀ one (Nat.le_succ e.length))
  have fact : (e.length.factorial:ℝ) ≤ ((e.length+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ _)
  simp only [List.length_append,List.length_singleton]
  exact mul_le_mul (mul_le_mul ((mul_le_mul_of_nonneg_right hQ hB).trans_eq (one_mul B)) grow
    (pow_nonneg hR _) hB) (pow_le_pow_left₀ (by positivity) fact 2) (sq_nonneg _)
    (mul_nonneg hB (pow_nonneg (zero_le_one.trans one) _))

theorem mean_scalar_physical_word_rates :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {T H μ : ℝ}, 0 < T → 0 ≤ H → 0 ≤ μ →
      ∀ (t : Icc (0:ℝ) T) (b : ℕ) (L : SpaceTime → SoundState),
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let d (i : ℕ) := List.replicate i ((1,0):SpaceTime)
      let f (i : ℕ) (x : Space) := orderedDerivativeWithin S (d i) (fun z => (L z).snd) (t,x)
      let M := C*(1+H)^3
      ContDiffOn ℝ ∞ L S →
      (∀ i ≤ b, SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) i (t,x))
        (H*μ^(if i = 0 then 1 else 2 : ℕ)) H) →
      SpatialGevreySup (fun x => (L (t,x)).snd) (H*μ^2) H →
      SpatialGevreyL2 (gradient (fun x => (L (t,x)).snd)) (H*μ^2) H →
      ∀ i ≤ b, ∀ l : List (Fin 3), let D := orderedDerivative (l.map axis) (f i)
        let cost := M^(l.length+1)*(l.length.factorial:ℝ)^2
        (∀ x, ‖D x‖ ≤ μ^2*cost) ∧ MemLp D 2 volume ∧
          lpNorm D 2 volume ≤ μ^(if i+l.length = 0 then 1 else 2 : ℕ)*cost := by
  let π := WithLp.fstL 2 ℝ ℝ Space
  obtain ⟨E,hE,embed⟩ := exists_SpatialGevreySup_of_L2 (F := ℝ)
  let C := 5+‖π‖+73*E*‖π‖
  have π₀ := norm_nonneg π
  have ec : 0 ≤ 73*E*‖π‖ := by positivity
  have caps : 4 ≤ C ∧ ‖π‖ ≤ C ∧ 73*E*‖π‖ ≤ C := by dsimp only [C]; exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨C,(by linarith [caps.1]),?_⟩
  intro T H μ hT hH hμ t b L S d f M sL rate sup grad i hi l D cost
  have hC : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 4).trans caps.1
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let Z := soundFibreEquiv ∘ L
  have sZ : ContDiffOn ℝ ∞ Z S := soundFibreEquiv.contDiff.comp_contDiffOn sL
  have smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : SpaceTime → F}
      (sg : ContDiffOn ℝ ∞ g S) : ContDiff ℝ ∞ (fun x : Space => g (t,x)) := contDiffOn_univ.mp
    (sg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have sJet := smooth (orderedDerivativeWithin_contDiffOn hs sZ (d i))
  have sf := smooth (orderedDerivativeWithin_contDiffOn hs sL.snd (d i))
  have form : f i = π ∘ (fun x => soundSlabTimeJet S Z i (t,x)) := by
    funext x
    exact orderedDerivativeWithin_map hs sZ π (d i) (show ((t:ℝ),x) ∈ S from ⟨t.property,mem_univ x⟩)
  have read := (rate i hi).postcomp sJet π
  change SpatialGevreyL2 (π ∘ (fun x => soundSlabTimeJet S Z i (t,x))) (‖π‖*(H*μ^(if i = 0 then 1 else 2 : ℕ))) H at read
  rw [← form] at read
  let K := 1+H
  have one : 1 ≤ K := le_add_of_nonneg_right hH
  have hk := zero_le_one.trans one
  have Hk : H ≤ K := le_add_of_nonneg_left zero_le_one
  have k3 : K ≤ K^3 := by simpa only [pow_one] using pow_le_pow_right₀ one (by decide : 1 ≤ 3)
  have M4 : 4*K ≤ M := mul_le_mul caps.1 k3 hk (zero_le_one.trans hC)
  have mK : K ≤ M := (by linarith only [hk] : K ≤ 4*K).trans M4
  have mH := Hk.trans mK
  have pH : ‖π‖*H ≤ M := mul_le_mul caps.2.1 (Hk.trans k3) hH (zero_le_one.trans hC)
  have raise {A R : ℝ} (hA : A ≤ M) (hR : 0 ≤ R) (lR : R ≤ M) {ε : ℝ} (hε : 0 ≤ ε) :
      (A*ε)*R^l.length*(l.length.factorial:ℝ)^2 ≤ ε*cost := by
    have g := mul_le_mul hA (pow_le_pow_left₀ hR lR l.length) (pow_nonneg hR _) (hk.trans mK)
    calc
      _ = ε*((A*R^l.length)*(l.length.factorial:ℝ)^2) := by ring
      _ ≤ ε*((M*M^l.length)*(l.length.factorial:ℝ)^2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g (sq_nonneg _)) hε
      _ = ε*cost := by dsimp only [cost]; rw [pow_succ]; ring
  have v := read l
  have rOrd := pow_nonneg hμ (if i=0 then 1 else 2 : ℕ)
  have weak := raise pH hH mH rOrd
  rw [mul_assoc ‖π‖ H] at weak
  by_cases iz : i = 0
  · subst i
    have st := sup l
    refine ⟨fun x => (st x).trans (raise mH hH mH (sq_nonneg μ)),v.1,?_⟩
    by_cases el : l = []
    · subst l
      simpa only [List.length_nil,Nat.zero_add,if_pos rfl,ite_true,pow_one] using v.2.trans weak
    · have dσ := scalar_positive_words_of_gradient (smooth sL.snd) (mul_nonneg hH (sq_nonneg μ)) hH grad l el
      have active : 0 + l.length ≠ 0 := by simpa only [Nat.zero_add] using (List.length_pos_iff.mpr el).ne'
      rw [if_neg active]
      exact dσ.2.trans (raise mH hk mK (sq_nonneg μ))
  · have pos : i+l.length ≠ 0 := by omega
    rw [if_neg iz] at read v weak
    have us := embed (mul_nonneg π₀ (mul_nonneg hH (sq_nonneg μ))) hH sf read
    have qk : 1+8*H+(4*H)^2*4 ≤ 73*K^2 := by dsimp only [K]; nlinarith only [hH,sq_nonneg H]
    have amp : E*(1+8*H+(4*H)^2*4)*(‖π‖*H) ≤ M := calc
      _ ≤ E*(73*K^2)*(‖π‖*K) := mul_le_mul (mul_le_mul_of_nonneg_left qk hE.le)
        (mul_le_mul_of_nonneg_left Hk π₀) (mul_nonneg π₀ hH) (by positivity)
      _ = (73*E*‖π‖)*K^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right caps.2.2 (pow_nonneg hk _)
    have rad := (mul_le_mul_of_nonneg_left Hk (by norm_num : (0:ℝ) ≤ 4)).trans M4
    have price := raise amp (by positivity : 0 ≤ 4*H) rad (sq_nonneg μ)
    rw [mul_assoc (E*(1+8*H+(4*H)^2*4)),mul_assoc ‖π‖ H] at price
    exact ⟨fun x => (us l x).trans price,v.1,by rw [if_neg pos]; exact v.2.trans weak⟩

end ChaplyginBlowup.Seed
