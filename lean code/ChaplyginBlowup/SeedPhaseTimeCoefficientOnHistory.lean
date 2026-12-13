import ChaplyginBlowup.SeedPreparedVelocityAllTimeSup
import ChaplyginBlowup.SeedPreparedNormalAllTime
import ChaplyginBlowup.SeedUniformClosedTimeSup

/-! The coefficient of the angular derivative in the scaled physical
time operator is the phase time derivative of this history.  Use the
transport equation on the closed slab to estimate it. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.phase_time_coefficient (b : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (hr : 0 < r)
    (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ H D : ℝ, 0 < H ∧ 0 < D ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let G (z : SpaceTime) := fderivWithin ℝ φ S z (1,0)
    ContDiffOn ℝ ∞ G S ∧ ∀ (t : Icc (0:ℝ) T) i, i ≤ b → SpatialGevreySup
      (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) G (t,x)) H D := by
  obtain ⟨V₀,Rv,hv,rv,velocity⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨C,Rc,hc,rc,normal⟩ := PreparedFiniteSeedHistory.normal_time_grades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  let B₀ := -(innerSL ℝ (E := Space))
  let H := (2:ℝ)^b*(‖B₀‖*C*V₀)
  let D := max Rc Rv
  have hp : 0 < D := rc.trans_le (le_max_left _ _)
  have h : 0 ≤ H := by dsimp only [H]; positivity
  refine ⟨1+H,2*D,by positivity,by positivity,?_⟩
  intro X τ μ hτ hμ unit N w φ m a P₂ V K data T S G
  have ht : 0 < T := div_pos hτ hμ
  have s := data
  obtain ⟨_,_,_,_,_,_,sw,sφ,sm,_,_,_,geom,_⟩ := s
  let v (z : SpaceTime) := w.v z.1 z.2
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have formula : EqOn G (fun z => B₀ (m z) (v z)) S := by
    intro z hz
    let L := fderivWithin ℝ φ S z
    have sol : L (1,v z)=0 := (geom z hz).2.2
    have splitVec : ((1,v z):SpaceTime)=(1,0)+(0,v z) := by simp
    rw [splitVec,map_add] at sol
    have space : L (0,v z) = ⟪m z,v z⟫_ℝ := calc
      _ = fderiv ℝ (fun x => φ (z.1,x)) z.2 (v z) := (congrArg (fun L : Space →L[ℝ] ℝ => L (v z))
        (fderiv_spaceSlice (sφ.differentiableOn (by simp)) hz.1 z.2)).symm
      _ = _ := by rw [(geom z hz).1,inner_gradient_left]
    change L (1,0) = -⟪m z,v z⟫_ℝ
    linarith only [sol,space]
  refine ⟨(sφ.fderivWithin unique (m := ∞) (by simp)).clm_apply contDiffOn_const,?_⟩
  intro t i hi
  let jets (k : ℕ) := List.replicate k ((1,0):SpaceTime)
  have form : (fun x : Space => orderedDerivativeWithin S (jets i) G (t,x)) =
      fun x => orderedDerivativeWithin S (jets i) (fun z => B₀ (m z) (v z)) (t,x) :=
    funext fun x => orderedDerivativeWithin_congr_eqOn formula _ (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  rw [form]
  have bound := bilinear_time_uniform_sup B₀ ht hp.le hc.le hv.le i t m v sm sw.fst
    (fun k hk => spatialGevreySup_mono (mul_nonneg hc.le (pow_nonneg hμ.le _)) rc.le
      (mul_le_of_le_one_right hc.le (pow_le_one₀ hμ.le unit)) (le_max_left _ _) (normal hτ hμ unit data t k (hk.trans hi)))
    (fun k hk => spatialGevreySup_mono (mul_nonneg hv.le (pow_nonneg hμ.le _)) rv.le
      (mul_le_of_le_one_right hv.le (pow_le_one₀ hμ.le unit)) (le_max_right _ _) (velocity hτ hμ unit data t k (hk.trans hi)))
  exact spatialGevreySup_mono (by positivity) (by positivity)
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)
        (by positivity : 0 ≤ ‖B₀‖*C*V₀)).trans (le_add_of_nonneg_left zero_le_one)) le_rfl bound

end ChaplyginBlowup.Seed
