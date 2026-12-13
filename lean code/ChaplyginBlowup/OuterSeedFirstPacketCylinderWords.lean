import ChaplyginBlowup.OuterSeedFirstPacketMixedBudget
import ChaplyginBlowup.SoundProfileClosedWordArrayBudget

/-! Export the first actual profile in the measured cylinder arrays of the
finite recurrence. No time differentiation is taken on the activation
comparison factor, which is fixed at the selected time slice. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap EulerPacketMovingFrame
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic Angle Ray TimeSobolev DerivativeWeight

private theorem within_word_append {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set SpaceTime) (u : SpaceTime → E) (l k : List SpaceTime) :
    orderedDerivativeWithin S (l++k) u = orderedDerivativeWithin S l (orderedDerivativeWithin S k u) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append,orderedDerivativeWithin,ih]

/-- Identify the two mixed-word readouts on the original closed time
slab, including the one-sided derivatives at both time endpoints. -/
theorem closedProfileAngleWord_eq_profileMixedJet {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {u : SpaceTime × ℝ → E}
    (hu : ContDiffOn ℝ ∞ u ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)))
    (t : Icc (0:ℝ) T) (k j : ℕ) (l : List (Fin 3)) (y : Space × ℝ) :
    closedProfileAngleWord t ((l.map fun i => ((0:ℝ),axis i))++List.replicate k ((1,0):SpaceTime)) j u y =
      profileMixedJet T u t k j l y := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  let d := List.replicate k ((1,0):SpaceTime)
  let α := List.replicate j ((0,1):SpaceTime × ℝ)
  let U (z : SpaceTime) := orderedDerivativeWithin Ω α u (z,y.2)
  let W := orderedDerivativeWithin S d U
  have hi := uniqueDiffOn_Icc hT
  have hs : UniqueDiffOn ℝ S := hi.prod uniqueDiffOn_univ
  have hU : ContDiffOn ℝ ∞ U S := (orderedDerivativeWithin_contDiffOn (hs.prod uniqueDiffOn_univ) hu α).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz => ⟨hz,mem_univ _⟩)
  have hW : ContDiffOn ℝ ∞ W S := orderedDerivativeWithin_contDiffOn hs hU d
  have hL : (l.map fun i => ((0:ℝ),axis i)) = (l.map axis).map (fun e => (0,e)) := by
    rw [List.map_map]
    rfl
  change orderedDerivativeWithin S ((l.map fun i => ((0:ℝ),axis i))++d) U (t,y.1) = _
  rw [hL,within_word_append,orderedDerivativeWithin_spaceSlice hi hW t.property]
  have eq : (fun x : Space => W (t,x)) = fun x => orderedDerivativeWithin Ω α
      (orderedDerivativeWithin Ω (List.replicate k (((1,0):SpaceTime),(0:ℝ))) u) ((t,x),y.2) :=
    funext fun x => profile_time_angle_exchange hT k j hu (t,x) ⟨t.property,mem_univ x⟩ y.2
  change orderedDerivative (l.map axis) (fun x => W (t,x)) y.1 = _
  rw [eq]
  rfl

/-- The first two profiles, with the first profile in the same weighted
cylinder arrays as the finite-profile source and mean estimates. -/
def FirstOuterPacketCylinderWordBounds {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (hμ : 0 ≤ μ)
    (c : SpaceTime → ℝ) (N : ℕ) (aw Rw budget : ℝ) : Prop :=
  let T := S/μ
  let I := Icc (0:ℝ) T
  let D := ray.data
  let s₀ := leftEndpoint ray.time_pos.le
  let ball := Metric.closedBall (0:Space) (K*(ℓ/2))
  let L := ‖soundFibreEquiv.toContinuousLinearMap‖
  ∃ (F F₁ Z Z₁ : ℝ → ℝ) (geometry : PhysicalGeometryConclusion D F F₁ Z Z₁)
    (hEnd : μ*T ≤ D.time D.H) (a : SpaceTime → Space) (V : ℕ → SoundProfile) (H r A : ℝ),
    let g := geometryActivationWeight geometry hμ hEnd
    FirstOuterPacketLeadingProfilesOn ray c N a V ∧
    (∀ t, 0 < g t ∧ D.amplitude*g t ≤ 8*Real.exp 6*D.δ*D.hchild/D.s₀) ∧ g s₀ = 1 ∧
    1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ budget ∧
    ∀ (t : I) (k : ℕ), k ≤ 2 → ∀ m,
      let J := profileSlabTimeWordJet transverseLabelAngleAxis (D.amplitude*g t)⁻¹ (profileSoundFibre (V 1)) k t m
      let B := L*(μ*H)*weight m A r
      let C := Real.sqrt Angle.period*(((volume : Measure Space) ball)^(1/2:ℝ)).toReal*(1+K*(ℓ/2)/Rw)^aw
      let U := profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre (V 1)) k t m
      let ampMax := 8*Real.exp 6*D.δ*D.hchild/D.s₀
      (∀ y, ‖J y‖ ≤ B) ∧
      MemLp J 2 (profileCylinderMeasure aw Rw) ∧ lpNorm J 2 (profileCylinderMeasure aw Rw) ≤ C*B ∧
      MemLp J ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm J ∞ (profileCylinderMeasure 0 Rw) ≤ B ∧
      (∀ y, ‖U y‖ ≤ ampMax*B) ∧
      MemLp U 2 (profileCylinderMeasure aw Rw) ∧ lpNorm U 2 (profileCylinderMeasure aw Rw) ≤ ampMax*(C*B)

theorem FirstOuterPacketCylinderWordBounds.mono_budget
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} {ray : FirstOuterRayPhysicalFlow μ S ℓ K v}
    {hμ : 0 ≤ μ} {c : SpaceTime → ℝ} {N : ℕ} {aw Rw d b : ℝ}
    (h : FirstOuterPacketCylinderWordBounds ray hμ c N aw Rw d) (hdb : d ≤ b) :
    FirstOuterPacketCylinderWordBounds ray hμ c N aw Rw b := by
  rcases h with ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,r,A,hLead,hg,hg₀,hH,hr,hA,hLog,hJets⟩
  exact ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,r,A,hLead,hg,hg₀,hH,hr,hA,hLog.trans hdb,hJets⟩

set_option maxHeartbeats 20000000 in
/-- Pass from the ordered scalar mixed derivatives of the same first
profile to the actual array on K's density measure. The number of
ordered entries is absorbed in the spatial radius `4*r`. -/
theorem FirstOuterPacketMixedBounds.cylinderWordBounds
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} {ray : FirstOuterRayPhysicalFlow μ S ℓ K v}
    {hμ : 0 ≤ μ} {c : SpaceTime → ℝ} {N : ℕ} {aw Rw b : ℝ}
    (hScale : 0 ≤ 1+K*(ℓ/2)/Rw)
    (h : FirstOuterPacketMixedBounds ray hμ c N aw Rw b) :
    FirstOuterPacketCylinderWordBounds ray hμ c N aw Rw (b+Real.log 4) := by
  rcases h with ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,r,A,hLead,hg,hg₀,hH,hr,hA,hLog,hJets⟩
  have hData := hLead
  rcases hData with ⟨hAmplitude,_,_,_,hV1,hV1s,_⟩
  let T := S/μ
  let I := Icc (0:ℝ) T
  let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc (0:ℝ) Angle.period))
  let g := geometryActivationWeight geometry hμ hEnd
  let W (z : SpaceTime × ℝ) := (V 1 z).fst
  let e : Space →L[ℝ] SoundState := inl ℝ Space ℝ
  have hs : ContDiffOn ℝ ∞ W ((I ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) := hV1s.fst
  have he : V 1 = e ∘ W := by
    funext z
    change V 1 z = ((V 1 z).fst,(0:ℝ))
    rw [hV1]
  have hLog' : Real.log H+Real.log (4*r)+A ≤ b+Real.log 4 := by
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hr).ne']
    linarith only [hLog]
  refine ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,4*r,A,hLead,hg,hg₀,hH,by linarith only [hr],hA,hLog',?_⟩
  intro t k hk m J B C U ampMax
  let amp := ray.data.amplitude*g t
  let q := amp⁻¹
  have hamp : 0 < amp := mul_pos hAmplitude (hg t).1
  let Q := μ*H*weight m A r
  have hQ : 0 ≤ Q := by dsimp only [Q,weight]; positivity
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hScale _)
  have read (h₀ j : ℕ) (l : Fin h₀ → Fin 3) (hl : h₀+j = m) :
      let ds := ((List.ofFn (axis ∘ l)).map fun d => ((0:ℝ),d))++List.replicate k ((1,0):SpaceTime)
      let U (y : Space × ℝ) := q • closedProfileAngleWord t ds j (V 1) y
      (∀ y, ‖U y‖ ≤ Q) ∧
        eLpNorm (fun y : Space × ℝ => conjugatingWeight aw Rw y.1 • U y) 2 ν ≤ ENNReal.ofReal (C*Q) := by
    intro ds U
    let J₀ (y : Space × ℝ) := q • profileMixedJet T W t k j (List.ofFn l) y
    let W₀ (y : Space × ℝ) := conjugatingWeight aw Rw y.1 • J₀ y
    have hId (y : Space × ℝ) : U y = e (J₀ y) := by
      have hL : List.ofFn (axis ∘ l) = (List.ofFn l).map axis := List.map_ofFn.symm
      dsimp only [U,J₀]
      rw [he,closedProfileAngleWord_map ray.time_pos e hs,Function.comp_apply,← map_smul]
      congr 2
      dsimp only [ds]
      rw [hL,List.map_map]
      exact closedProfileAngleWord_eq_profileMixedJet ray.time_pos hs t k j (List.ofFn l) y
    have hNorm (y : Space) : ‖e y‖ = ‖y‖ := by
      change ‖(y,(0:ℝ))‖ = ‖y‖
      change max ‖y‖ ‖(0:ℝ)‖ = ‖y‖
      rw [norm_zero,max_eq_left (norm_nonneg _)]
    have hb := hJets t k hk j (List.ofFn l)
    have hm : (List.ofFn l).length+j = m := by simpa only [List.length_ofFn] using hl
    simp only [hm] at hb
    have hM : MemLp W₀ 2 ν := hb.2.1
    have hLp : lpNorm W₀ 2 ν ≤ C*Q := by
      simpa only [C,Q,mul_assoc] using hb.2.2
    refine ⟨fun y => ?_,?_⟩
    · rw [hId,hNorm]
      exact hb.1 y
    · have heq : eLpNorm (fun y : Space × ℝ => conjugatingWeight aw Rw y.1 • U y) 2 ν = eLpNorm W₀ 2 ν := by
        apply eLpNorm_congr_norm_ae
        exact Filter.Eventually.of_forall (fun y => by rw [hId,← map_smul,hNorm])
      rw [heq,← ofReal_lpNorm hM]
      exact ENNReal.ofReal_le_ofReal hLp
  have measured := closedProfile_physical_array_bounds_of_closed_words (a := aw) (R := Rw)
    ray.time_pos (mul_nonneg hC hQ) hQ (V 1) t k m q hV1s read
  have hB : (4:ℝ)^m*‖soundFibreEquiv.toContinuousLinearMap‖*Q = B := by
    dsimp only [Q,B,weight]
    rw [mul_pow]
    ring
  have hCB : (4:ℝ)^m*‖soundFibreEquiv.toContinuousLinearMap‖*(C*Q) = C*B := by
    rw [← hB]
    ring
  let L := soundFibreEquiv.toContinuousLinearMap
  let M := ‖L‖*Q
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) hQ
  have hSize : 1 ≤ (4:ℝ)^m := one_le_pow₀ (by norm_num)
  have hPoint (y : Space × ℝ) : ‖J y‖ ≤ B := by
    have entry (w : Fin m → Fin 4) : ‖J y w‖ ≤ M := by
      obtain ⟨h,j,l,hm,he⟩ := profileSlabTimeWordJet_entry_eq_closedProfileAngleWord
        ray.time_pos (V 1) t k m q w hV1s
      rw [show J y w = L (q • closedProfileAngleWord t
        (((List.ofFn (axis ∘ l)).map fun d => (0,d))++List.replicate k ((1,0):SpaceTime)) j (V 1) y)
        from (he y).trans (L.map_smul q _).symm]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((read h j l hm).1 y) (norm_nonneg _))
    have hB' : B = (4:ℝ)^m*M := hB.symm.trans (mul_assoc _ _ _)
    rw [hB']
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) hM)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _w : Fin m → Fin 4, M^2 :=
        Finset.sum_le_sum fun w _ => pow_le_pow_left₀ (norm_nonneg _) (entry w) 2
      _ = (4:ℝ)^m*M^2 := by
        simp [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ((4:ℝ)^m*M)^2 := by
        rw [mul_pow ((4:ℝ)^m) M]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hSize (by norm_num : (2:ℕ) ≠ 0)) (sq_nonneg M)
  have hRaw : U = amp • J := by
    funext y
    change (1:ℝ) • orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (profileSoundFibre (V 1)) k t) y m =
      amp • (amp⁻¹ • orderedWordJet transverseLabelAngleAxis
        (profileSlabTimeSlice T (profileSoundFibre (V 1)) k t) y m)
    rw [smul_smul,mul_inv_cancel₀ hamp.ne']
  have hLp : lpNorm J 2 (profileCylinderMeasure aw Rw) ≤ C*B := measured.2.1.trans_eq hCB
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hPoint (0,0))
  have hBulk : 0 ≤ C*B := mul_nonneg hC hB₀
  refine ⟨hPoint,measured.1,hLp,measured.2.2.1,measured.2.2.2.trans_eq hB,?_,?_,?_⟩
  · intro y
    rw [hRaw,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hamp]
    exact (mul_le_mul_of_nonneg_left (hPoint y) hamp.le).trans
      (mul_le_mul_of_nonneg_right (hg t).2 hB₀)
  · rw [hRaw]
    exact measured.1.const_smul amp
  · rw [hRaw,lpNorm_const_smul]
    change ‖amp‖ * lpNorm J 2 (profileCylinderMeasure aw Rw) ≤ ampMax*(C*B)
    rw [Real.norm_eq_abs,abs_of_pos hamp]
    exact (mul_le_mul_of_nonneg_left hLp hamp.le).trans
      (mul_le_mul_of_nonneg_right (hg t).2 hBulk)

end ChaplyginBlowup.Seed
