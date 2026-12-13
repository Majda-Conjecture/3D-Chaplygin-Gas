import ChaplyginBlowup.SeedActualWeightedResidualAtMach
import ChaplyginBlowup.SeedFrequencyForNewtonTrial
import ChaplyginBlowup.SeedNewtonPayoffAtOriginalLogarithm

/-! Keep the actual profile costs visible until after the two extra powers
of the Newton trial are known. The finite family, the controlled Fourier
data and the two cylinders on the resulting Mach interval are identical. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev

set_option maxRecDepth 6500 in
theorem exists_actual_profiles_for_newton_trial {s η Cq dR : ℝ}
    (hs : (5:ℝ)/2 < s) (hη : 0 < η) (hc : 0 ≤ Cq) (hd : 1 ≤ dR)
    (b : ℕ) (hb : 2 ≤ b) :
    let Rm := s+11+s/η
    let q₀ := ⌊max (s+8) 20⌋₊+1
    let N := ⌊(2*Cq+dR+2)*(1+Rm)+2⌋₊+1
    ∃ speed A Q At Qt B Rn P r M Mt D : ℝ, ∃ q p kCyl : ℕ,
    2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ B ∧ 0 < Rn ∧ 1 ≤ P ∧
    0 < r ∧ 0 < M ∧ 0 < Mt ∧ 0 < D ∧ 2 ≤ N ∧
    ∀ k j : ℕ,
    let cost := max (max (p:ℝ) (q*2+3:ℕ)) (max (max (kCyl:ℝ) k) (max (j:ℝ) 9034))
    let L : ℝ := (⌊max (10*(cost+q₀+100)) (1506/Rm)⌋₊:ℝ)+1
    1 ≤ L ∧ 1506 < Rm*L ∧ (q*2+3:ℕ) < L ∧ (k:ℝ) ≤ L ∧
    (j:ℝ) ≤ ((N:ℝ)-1-Rm)*L ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let freq := X^L
      let τ := 6*X^(-(498:ℝ))
      let T := τ/μ
      let R := μ⁻¹*X^(9034:ℕ)
      let G := 1+(1+Rm)*Real.log freq
      0 < μ ∧ μ ≤ 1/2 ∧ 16 ≤ X ∧ 1 ≤ freq ∧ μ=freq^(-Rm) ∧ 0 < τ ∧ τ ≤ 1 ∧
      1 ≤ R ∧ T ≤ R ∧ 1 ≤ G ∧ Real.log freq ≤ G ∧ Cq*G ≤ (N:ℝ)*Real.log freq ∧
      R*Real.exp (-((N:ℝ)*Real.log freq)+Cq*G) ≤ μ^2*freq⁻¹ ∧
      ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
        (V : ℕ → SoundProfile) (K : Set Space),
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K ∧
      (∀ i, 1 ≤ i → i ≤ N → CompletedProfileMixedGrades T X μ b q (V i)) ∧
      let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
      let U (z : SpaceTime) := W z+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
      (∃ vB cB : ℝ, (∀ i : Fin 3, HasNormAtMost s (fun x => (U (0,x)).fst i) vB) ∧
        HasNormAtMost s (fun x => (U (0,x)).snd-1) cB ∧
        HasNormAtMost s (fun x => ((U (0,x)).snd)⁻¹-1) cB ∧ 3*vB+cB ≤ D*μ^(1/(1+η))) ∧
      2+speed*T < R ∧ ∀ aw ∈ Ioo (1:ℝ) (3/2), FiniteSeedWeightedCylinders T freq X kCyl N aw R W φ V := by
  intro Rm q₀ N
  have sp : 0 < s := (by norm_num : (0:ℝ) < 5/2).trans hs
  obtain ⟨room,ratio,_⟩ := exists_seedFrequencyParameters sp.le hη q₀ Cq dR (fun _ => 0)
  change s+10 < Rm at room
  change s/Rm < η/(1+η) at ratio
  have rm : 1 ≤ Rm := by linarith only [sp,room]
  have rp := zero_lt_one.trans_le rm
  have sq : s < (q₀:ℝ) := by
    dsimp only [q₀]
    rw [Nat.cast_add_one]
    exact ((lt_add_of_pos_right s (by norm_num : (0:ℝ) < 8)).trans_le (le_max_left _ _)).trans (Nat.lt_floor_add_one _)
  have two : 2 ≤ N := (frequency_for_newton_trial rp hc hd q₀ 0 0 0 0 0).1
  obtain ⟨speed,A,Q,At,Qt,B,Rn,P,r,M,Mt,D,q,p,kCyl,spd,ap,qp,atp,qtp,bn,rp₀,pp,rad,mp,mtp,dp,select⟩ :=
    exists_actualSeed_weighted_residual_at_mach N b q₀ two hb sp sq hη
  refine ⟨speed,A,Q,At,Qt,B,Rn,P,r,M,Mt,D,q,p,kCyl,spd,ap,qp,atp,qtp,bn,rp₀,pp,rad,mp,mtp,dp,two,?_⟩
  intro k j cost L
  obtain ⟨_,l₁,time,payP,payCol,head,payK,payJ,payRad⟩ := frequency_for_newton_trial rp hc hd q₀ p q kCyl k j
  have lp : 0 < L := zero_lt_one.trans_le l₁
  obtain ⟨μ₀,hμ₀,cap,chosen⟩ := select (L := L) (Rm := Rm) lp payP payCol rp ratio.le
  have small : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ μ₀ :=
    eventually_nhdsWithin_of_eventually_nhds (mem_of_superset (Iio_mem_nhds hμ₀) Iio_subset_Iic_self)
  have grow := tendsto_rpow_neg_nhdsGT_zero
    (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) (mul_pos rp lp))
  refine ⟨l₁,time,head,payK,payJ,?_⟩
  filter_upwards [self_mem_nhdsWithin,small,grow.eventually (eventually_ge_atTop (16:ℝ))] with μ hμ smallμ largeX
  intro X freq τ T R G
  have μp : 0 < μ := hμ
  obtain ⟨hx,hf,fm,ht,tau,_,w,φ,m,a,P₂,V,K,hist,grades,init,support,cyl⟩ := chosen μ μp smallμ
  change freq = μ^(-1/Rm) at fm
  have fp : 0 < freq := zero_lt_one.trans_le hf
  have back : μ = freq^(-Rm) := by
    rw [fm,← Real.rpow_mul μp.le,show (-1/Rm)*(-Rm)=1 by field_simp [rp.ne'],Real.rpow_one]
  have xpow : X^(9034:ℕ) ≤ freq := (Real.rpow_natCast _ _).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hx) payRad)
  have Rcap : R ≤ freq^(dR*(1+Rm)) := calc
    R = freq^Rm*X^(9034:ℕ) := by dsimp only [R]; rw [back,Real.rpow_neg fp.le,inv_inv]
    _ ≤ freq^Rm*freq := mul_le_mul_of_nonneg_left xpow (Real.rpow_nonneg fp.le _)
    _ = freq^(1+Rm) := by rw [Real.rpow_add fp (1:ℝ) Rm,Real.rpow_one,mul_comm]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hf (le_mul_of_one_le_left (add_nonneg zero_le_one rp.le) hd)
  obtain ⟨eq,g1,glog,_,budget,err⟩ := newton_payoff_at_original_logarithm hx l₁ rm hc
    (zero_le_one.trans hd) back Rcap
  rw [eq] at g1 glog budget err
  have tp : 0 ≤ T := (div_pos ht μp).le
  have dom := le_mul_of_one_le_left tp (one_le_two.trans spd)
  change 2+speed*T < R at support
  exact ⟨μp,smallμ.trans cap,largeX,hf,back,ht,tau,by linarith only [support,dom,tp],
    by linarith only [support,dom],g1,glog,budget,err,w,φ,m,a,P₂,V,K,hist,grades,init,support,cyl⟩

end ChaplyginBlowup.Seed
