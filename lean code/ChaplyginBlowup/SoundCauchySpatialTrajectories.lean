import ChaplyginBlowup.SoundCauchyConvergence

/-! Strong convergence of the genuine ordered spatial derivatives
preserves the initial data and the uniform Sobolev bounds. -/

noncomputable section

open Set Filter Finset
open scoped Topology

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

def soundCoordinateSobolevEnergy (m : ℕ) (v : List (Fin 3) → H) : ℝ :=
  ∑ k ∈ range (m+1), (m.choose k:ℝ)*∑ w : Fin k → Fin 3, ‖v (List.ofFn w)‖^2

theorem norm_soundCoordinateJet_le_sqrtEnergy (v : List (Fin 3) → H)
    (l : List (Fin 3)) {m : ℕ} (hl : l.length ≤ m) :
    ‖v l‖ ≤ Real.sqrt (soundCoordinateSobolevEnergy m v) := by
  let E (k : ℕ) := ∑ w : Fin k → Fin 3, ‖v (List.ofFn w)‖^2
  have hE (k : ℕ) : 0 ≤ E k := sum_nonneg fun w _ => sq_nonneg (‖v (List.ofFn w)‖)
  have hNon : 0 ≤ soundCoordinateSobolevEnergy m v :=
    sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (hE k)
  apply (Real.le_sqrt (norm_nonneg _) hNon).mpr
  calc
    _ ≤ E l.length := by
      simpa only [List.ofFn_get] using single_le_sum
        (f := fun w : Fin l.length → Fin 3 => ‖v (List.ofFn w)‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ l.get)
    _ ≤ (m.choose l.length:ℝ)*E l.length := le_mul_of_one_le_left (hE _) (by
      exact_mod_cast Nat.choose_pos hl)
    _ ≤ soundCoordinateSobolevEnergy m v := single_le_sum
      (f := fun k => (m.choose k:ℝ)*E k)
      (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hE k)) (mem_range.mpr (Nat.lt_succ_of_le hl))

set_option maxHeartbeats 11000000 in
theorem exists_soundCauchy_spatialTrajectories :
    ∃ (τ₀ : ℝ) (rate : ℕ → ℝ), 0 < τ₀ ∧ (∀ m, 0 < rate m) ∧
      ∀ (S T : ℝ), 0 < S → ∀ hT : 0 ≤ T, S*T ≤ τ₀ →
      ∀ (u₀ : List Space → H),
        (∀ l e, IsSpatialWeakDerivative e (u₀ l) (u₀ (e::l))) →
        soundCauchySobolevEnergy 5 u₀ ≤ S^2 →
        let I := Icc (0:ℝ) T
        let t₀ : I := ⟨0,le_rfl,hT⟩
        ∃ (V : List (Fin 3) → C(I,H)) (Y : ℕ → List Space → ℝ → H),
          (∀ l, V l t₀ = u₀ (l.map axis)) ∧
          (∀ t l i, IsSpatialWeakDerivative (axis i) (V l t) (V (i::l) t)) ∧
          (∀ t : I, soundCoordinateSobolevEnergy 5 (fun l => V l t) ≤ 4*S^2) ∧
          (∀ m ≥ 5, ∀ t : I, soundCoordinateSobolevEnergy m (fun l => V l t) ≤
            soundCauchySobolevEnergy m u₀*Real.exp (rate m*S*(t:ℝ))) ∧
          (∀ n l, Y n l 0 = spatialMollifier n (u₀ l)) ∧
          (∀ n l e t, IsSpatialWeakDerivative e (Y n l t) (Y n (e::l) t)) ∧
          ∃ (hY : ∀ n l t, t ∈ I → HasDerivWithinAt (Y n l)
            (spatialMollifierJet n l (soundMollifiedFlux n (Y n [] t))) I t),
            let W (n : ℕ) (l : List Space) : C(I,H) := ⟨fun t => Y n l t,
              continuousOn_iff_continuous_restrict.mp (fun t ht => (hY n l t ht).continuousWithinAt)⟩
            ∀ l, Tendsto (fun n => W n (l.map axis)) atTop (𝓝 (V l)) := by
  obtain ⟨τ₀,hτ₀,hUniform⟩ := exists_soundMollifiedCauchy_uniformSlab
  choose C hC' hE using fun m : {m : ℕ // 5 ≤ m} => exists_soundMollifiedCauchy_highEnergy_le m.property
  let rate (m : ℕ) := if hm : 5 ≤ m then C ⟨m,hm⟩ else 1
  have hRate (m : ℕ) : 0 < rate m := by
    unfold rate
    split
    · exact hC' _
    · exact zero_lt_one
  refine ⟨τ₀,rate,hτ₀,hRate,?_⟩
  intro S T hS hT hST u₀ hu₀ hU₀ I t₀
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  choose Y hY₀ hWeak hY hEnergy using fun n => hUniform S T hS hT hST u₀ n hu₀ hU₀
  have hC (n : ℕ) (l : List Space) : ContinuousOn (Y n l) I :=
    fun t ht => (hY n l t ht).continuousWithinAt
  let W (n : ℕ) (l : List Space) : C(I,H) :=
    ⟨fun t => Y n l t,continuousOn_iff_continuous_restrict.mp (hC n l)⟩
  have hStart (n : ℕ) (l : List Space) : Y n l 0 = spatialMollifier n (u₀ l) :=
    (hY₀ n l).trans (spatialMollifierJet_eq_of_weakDerivatives n u₀ hu₀ l)
  have hLow (n : ℕ) (t : ℝ) (ht : t ∈ I) (k : ℕ) (hk : k ≤ 5) :
      spatialWordMaximum (fun l => Y n l t) k ≤ 2*S := by
    refine (spatialWordMaximum_le_soundCauchySobolevEnergy_sqrt _ hk).trans ?_
    apply (Real.sqrt_le_left (by positivity : 0 ≤ 2*S)).mpr
    simpa only [mul_pow,show (2:ℝ)^2 = 4 by norm_num] using hEnergy n t ht
  have hCauchy : CauchySeq (fun n => W n []) :=
    soundMollifiedCauchy_cauchySeq (show 0 < 2*S by positivity) u₀
      (fun i => hu₀ [] (axis i)) Y (fun n => hStart n []) (fun n t l e => hWeak n l e t) hLow hY
  have hHigh (m : ℕ) (hm : 5 ≤ m) (n : ℕ) (t : I) :
      soundCauchySobolevEnergy m (fun l => Y n l t) ≤
        soundCauchySobolevEnergy m u₀*Real.exp (rate m*S*(t:ℝ)) := by
    have he := hE ⟨m,hm⟩ n S T hS (Y n) (hWeak n) (hY n) (hEnergy n) t t.property
    simp only [rate,dif_pos hm]
    refine he.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    simp_rw [hY₀ n]
    exact soundCauchySobolevEnergy_mollify_le n m u₀ hu₀
  have hBound (l : List (Fin 3)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖W n (l.map axis)‖ ≤ B := by
    let m := max 5 l.length
    let B := Real.sqrt (soundCauchySobolevEnergy m u₀*Real.exp (rate m*S*T))
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    refine ⟨B,hB,fun n => (ContinuousMap.norm_le _ hB).mpr fun t => ?_⟩
    change ‖Y n (l.map axis) t‖ ≤ B
    have hNorm := norm_weakWord_le_maximum (fun l => Y n l t) l.get
    rw [List.ofFn_get] at hNorm
    refine (hNorm.trans (spatialWordMaximum_le_soundCauchySobolevEnergy_sqrt _
      (le_max_right 5 l.length))).trans (Real.sqrt_le_sqrt ((hHigh m (le_max_left _ _) n t).trans ?_))
    have hNon := (hRate m).le
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 (by positivity)))
      (soundCauchySobolevEnergy_nonneg _ _)
  obtain ⟨V,hV,hV₀,hVWeak⟩ := exists_continuous_spatialJet_limit
    (fun n l => W n (l.map axis)) (fun n t l i => hWeak n (l.map axis) (axis i) t) hBound
    hCauchy t₀ (fun l => u₀ (l.map axis)) (fun n l => hStart n (l.map axis))
  have hLimEnergy (m : ℕ) (t : I) :
      Tendsto (fun n => soundCauchySobolevEnergy m (fun l => Y n l t)) atTop
        (𝓝 (soundCoordinateSobolevEnergy m (fun l => V l t))) := by
    unfold soundCauchySobolevEnergy soundCoordinateSobolevEnergy
    apply tendsto_finsetSum
    intro k _
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro w _
    have h := ((ContinuousMap.evalCLM ℝ t).continuous.tendsto (V (List.ofFn w))).comp
      (hV (List.ofFn w))
    exact h.norm.pow 2
  refine ⟨V,Y,hV₀,hVWeak,?_,?_,hStart,hWeak,hY,hV⟩
  · exact fun t => le_of_tendsto (hLimEnergy 5 t) (Eventually.of_forall fun n => hEnergy n t t.property)
  · exact fun m hm t => le_of_tendsto (hLimEnergy m t) (Eventually.of_forall fun n => hHigh m hm n t)

end ChaplyginBlowup.Acoustic
