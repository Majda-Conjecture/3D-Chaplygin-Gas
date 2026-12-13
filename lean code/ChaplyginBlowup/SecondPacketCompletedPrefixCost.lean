import ChaplyginBlowup.SecondPacketActualCompletedPrefix

/-! The finite-prefix constants in the second preparation consume a
single logarithmic budget before the fast frequency is selected. -/

noncomputable section
namespace ChaplyginBlowup.Seed
open Acoustic Ray

set_option maxRecDepth 11000 in
set_option maxHeartbeats 16000000 in
theorem second_packet_completed_prefix_log_cost
    (N : ℕ) (C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ D : ℝ, 0 < D ∧
    ∀ {B H r A L Hlead rlead Alead Hb rb Ab Plo T Kflow Peak J Jprop InvGap : ℝ},
      1 ≤ B → 1 ≤ H → 1 ≤ r → 0 ≤ A → 1 ≤ L →
      0 ≤ Hlead → 1 ≤ rlead → 0 ≤ Alead →
      1 ≤ Hb → 1 ≤ rb → 0 ≤ Ab → 1 ≤ Plo →
      Real.log H+Real.log r+A+Real.log L ≤ B →
      Real.log (1+Hlead)+Real.log rlead+Alead ≤ B →
      Real.log Hb+Real.log rb+Ab ≤ B → Real.log Plo ≤ B →
      (∀ x ∈ [T,6*Kflow^3,Peak,J,Jprop,InvGap,2], |x| ≤ Real.exp B) →
      let θ := (2*(((N+1:ℕ):ℝ)+1))⁻¹
      let Aall := A+Alead+(Ab+θ*(1+Ab))
      let rall := r*rlead*(2*rb)
      let Bc := 1+Sobolev.angularFourierFactor*Hb*((2*rb)^2*
        Real.exp (C₁*(1+Ab)*3^16*(θ⁻¹)^15))
      let ΞA := 1+Aall+Real.log Plo
      let primitives : List ℝ :=
        [T,H,6*Kflow^3,1+H,L,rall,Peak,Bc,J,Jprop,InvGap,2,Hlead,H*profileTimeFactor L (N+1)]
      let Ξ := ΞA+Real.log (1+(primitives.map abs).sum)
      ΞA ≤ Ξ ∧ Ξ ≤ D*B := by
  let θ := (2*(((N+1:ℕ):ℝ)+1))⁻¹
  let Q := C₁*3^16*(θ⁻¹)^15
  let F := Sobolev.angularFourierFactor
  let G := ((N+1).factorial:ℝ)
  let M := 10+F+2*Q+(N+1:ℕ)+2*G
  have θpos : 0 < θ := by dsimp only [θ]; positivity
  have θle : θ ≤ 1 := by
    unfold θ
    exact inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) (N+1)])
  have Qpos : 0 ≤ Q := by unfold Q; positivity [θpos]
  have Fpos : 0 < F := Sobolev.angularFourierFactor_pos
  have Gnonneg : 0 ≤ G := by unfold G; positivity
  have Mlarge : 10 ≤ M := by
    unfold M
    linarith only [Fpos,Qpos,Nat.cast_nonneg (α := ℝ) (N+1),Gnonneg]
  refine ⟨M+21,by linarith only [Mlarge],?_⟩
  intro B H r A L Hlead rlead Alead Hb rb Ab Plo T Kflow Peak J Jprop InvGap
    hB hH hr hA hL hHl hrl hAl hHb hrb hAb hPlo hd hl hb hp hgeo θ' Aall rall Bc ΞA primitives Ξ
  have B0 : 0 ≤ B := zero_le_one.trans hB
  have hlogH := Real.log_nonneg hH
  have hlogr := Real.log_nonneg hr
  have hlogL := Real.log_nonneg hL
  have hlogRl := Real.log_nonneg hrl
  have hlogHl := Real.log_nonneg (le_add_of_nonneg_right hHl)
  have hlogHb := Real.log_nonneg hHb
  have hlogRb := Real.log_nonneg hrb
  have logCap {x : ℝ} (hx : 0 < x) (h : Real.log x ≤ B) : x ≤ Real.exp B := by
    rw [← Real.exp_log hx]
    exact Real.exp_le_exp.mpr h
  have capH := logCap (zero_lt_one.trans_le hH) (by linarith only [hd,hlogr,hA,hlogL])
  have capr := logCap (zero_lt_one.trans_le hr) (by linarith only [hd,hlogH,hA,hlogL])
  have capL := logCap (zero_lt_one.trans_le hL) (by linarith only [hd,hlogH,hlogr,hA])
  have capHl := logCap (by linarith only [hHl] : 0 < 1+Hlead) (by linarith only [hl,hlogRl,hAl])
  have capRl := logCap (zero_lt_one.trans_le hrl) (by linarith only [hl,hlogHl,hAl])
  have capHb := logCap (zero_lt_one.trans_le hHb) (by linarith only [hb,hlogRb,hAb])
  have capRb := logCap (zero_lt_one.trans_le hrb) (by linarith only [hb,hlogHb,hAb])
  have abB : Ab ≤ B := by linarith only [hb,hlogHb,hlogRb]
  have aUp : Aall ≤ 5*B := by
    have hθTerm : θ'*(1+Ab) ≤ 1+Ab := mul_le_of_le_one_left (by positivity) θle
    dsimp only [Aall]
    linarith only [hd,hl,abB,hlogH,hlogr,hlogL,hlogHl,hlogRl,hθTerm,hB]
  have aPos : 0 ≤ Aall := by dsimp only [Aall]; positivity [θpos]
  have xiPos : 0 ≤ ΞA := by dsimp only [ΞA]; positivity [Real.log_nonneg hPlo]
  have xiCap : ΞA ≤ 7*B := by dsimp only [ΞA]; linarith only [hB,aUp,hp]
  have capTwo : (2:ℝ) ≤ Real.exp B := by linarith only [Real.add_one_le_exp B,hB]
  have expMono {x y : ℝ} (h : x ≤ y) : Real.exp (x*B) ≤ Real.exp (y*B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h B0)
  have capOneH : 1+H ≤ Real.exp (2*B) := calc
    _ ≤ 2*Real.exp B := by linarith only [capH,Real.one_le_exp B0]
    _ ≤ Real.exp B*Real.exp B := mul_le_mul_of_nonneg_right capTwo (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; ring_nf
  have capRadius : rall ≤ Real.exp (4*B) := calc
    _ ≤ Real.exp B*Real.exp B*(Real.exp B*Real.exp B) := by
      dsimp only [rall]
      gcongr
    _ = _ := by simp only [← Real.exp_add]; ring_nf
  have shifted : Real.exp (C₁*(1+Ab)*3^16*(θ'⁻¹)^15) ≤ Real.exp ((2*Q)*B) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = Q*(1+Ab) := by dsimp only [Q,θ']; ring
      _ ≤ Q*(2*B) := mul_le_mul_of_nonneg_left (by linarith only [abB,hB]) Qpos
      _ = _ := by ring
  have capF : F ≤ Real.exp (F*B) := by
    linarith only [le_mul_of_one_le_right Fpos.le hB,Real.add_one_le_exp (F*B)]
  have capProduct : F*Hb*((2*rb)^2*Real.exp (C₁*(1+Ab)*3^16*(θ'⁻¹)^15)) ≤
      Real.exp ((F+5+2*Q)*B) := calc
    _ ≤ Real.exp (F*B)*Real.exp B*((Real.exp B*Real.exp B)^2*Real.exp ((2*Q)*B)) := by
      gcongr
    _ = _ := by simp only [← Real.exp_add,← Real.exp_nat_mul]; push_cast; ring_nf
  have capBc : Bc ≤ Real.exp ((F+6+2*Q)*B) := calc
    _ ≤ 2*Real.exp ((F+5+2*Q)*B) := by
      dsimp only [Bc]
      linarith only [capProduct,Real.one_le_exp
        (show 0 ≤ (F+5+2*Q)*B by positivity [Fpos.le])]
    _ ≤ Real.exp B*Real.exp ((F+5+2*Q)*B) :=
      mul_le_mul_of_nonneg_right capTwo (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; ring_nf
  have capFact : G ≤ Real.exp (G*B) := by
    linarith only [le_mul_of_one_le_right (show 0 ≤ G by unfold G; positivity) hB,Real.add_one_le_exp (G*B)]
  have capTime : H*profileTimeFactor L (N+1) ≤ Real.exp ((1+(N+1:ℕ)+2*G)*B) := calc
    _ ≤ Real.exp B*(Real.exp B^(N+1)*(Real.exp (G*B))^2) := by
      unfold profileTimeFactor
      gcongr
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]; push_cast; ring_nf
  have modExp (x : ℝ) (h : x ≤ Real.exp B) : x ≤ Real.exp (M*B) :=
    h.trans (by simpa only [one_mul] using expMono (x := 1) (by linarith only [Mlarge]))
  have paid : ∀ x ∈ primitives, |x| ≤ Real.exp (M*B) := by
    intro x hx
    simp only [primitives,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact modExp _ (hgeo _ (by simp))
    · exact modExp _ (by rwa [abs_of_nonneg (zero_le_one.trans hH)])
    · exact modExp _ (hgeo _ (by simp))
    · rw [abs_of_nonneg (by positivity : 0 ≤ 1+H)]
      exact capOneH.trans (expMono (by linarith only [Mlarge]))
    · exact modExp _ (by rwa [abs_of_nonneg (zero_le_one.trans hL)])
    · rw [abs_of_nonneg (by dsimp only [rall]; positivity)]
      exact capRadius.trans (expMono (by linarith only [Mlarge]))
    · exact modExp _ (hgeo _ (by simp))
    · rw [abs_of_nonneg (by dsimp only [Bc]; positivity [Fpos.le])]
      exact capBc.trans (expMono (by dsimp only [M]; linarith only [Nat.cast_nonneg (α := ℝ) (N+1),Gnonneg]))
    · exact modExp _ (hgeo _ (by simp))
    · exact modExp _ (hgeo _ (by simp))
    · exact modExp _ (hgeo _ (by simp))
    · exact modExp _ (hgeo _ (by simp))
    · rw [abs_of_nonneg hHl]
      exact modExp _ ((le_add_of_nonneg_left zero_le_one).trans capHl)
    · rw [abs_of_nonneg (mul_nonneg (zero_le_one.trans hH) (profileTimeFactor_nonneg (zero_le_one.trans hL) _))]
      exact capTime.trans (expMono (by dsimp only [M]; linarith only [Fpos,Qpos]))
  obtain ⟨below,_,upper⟩ := finiteProfilePrimitiveLogBudget xiPos primitives
  have e := upper (mul_nonneg (by linarith only [Mlarge] : 0 ≤ M) B0) paid
  have count : Real.log (1+(primitives.length:ℝ)) ≤ 14 := by
    norm_num only [primitives,List.length_cons,List.length_nil,Nat.cast_ofNat]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 15)
    norm_num at h ⊢
    exact h
  exact ⟨below,by linarith only [e,count,xiCap,hB]⟩

end ChaplyginBlowup.Seed
