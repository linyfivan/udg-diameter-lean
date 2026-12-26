module

public import EnvelopeRoundsRamAudit

namespace BaselineAudit

open UDG.Ram Set

set_option maxHeartbeats 2000000 in
public theorem envRoundsProgram_exec {w W Q base Lbase : ℕ} {wantMin : Bool} {lo R hi : ℝ}
    {centers : List (ℝ × ℝ)} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (positive : lo < hi) (nonempty : centers ≠ [])
    (full : ∀ p ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2)
    (work : W + 17 ≤ Q) (lensAbove : Q + 19 ≤ Lbase)
    (lensBelow : Lbase + (Nat.clog 2 centers.length + 1) * 2 ^ Nat.clog 2 centers.length ≤ base)
    (fitsTop : base + Nat.clog 2 centers.length * (9 * 2 ^ Nat.clog 2 centers.length) +
      3 * 2 ^ Nat.clog 2 centers.length < 2 ^ w)
    (cells : EnvRoundCells σ.memory Q base (base + 2 ^ Nat.clog 2 centers.length) Lbase
      (9 * 2 ^ Nat.clog 2 centers.length) (2 ^ Nat.clog 2 centers.length)
      (2 ^ Nat.clog 2 centers.length / 2) 1 (Nat.clog 2 centers.length) lo R)
    (leaves : BlockArray σ.memory base (base + 2 ^ Nat.clog 2 centers.length) Lbase 1
      ((padCenters centers).map fun p ↦ [(hi, p)])) :
    let D := Nat.clog 2 centers.length
    let N := 2 ^ D
    ∃ t, paddedLowerEnvelopeTree centers = some t ∧
      isCommonLowerEnvelope wantMin R lo hi centers.toFinset (t.value wantMin R)
        (t.envelope wantMin R lo hi) ∧
      (t.envelope wantMin R lo hi).length ≤ centers.toFinset.card ∧
      ∃ (k : ℕ) (out : Store w), Exec tape (envRoundsProgram wantMin W Q) σ cursor k (.normal out cursor) ∧
        ArcRecordWords out.memory (base + D * (9 * N)) (base + N + D * (9 * N))
          (t.envelope wantMin R lo hi) ∧
        out.memory (BitVec.ofNat w (Lbase + D * N)) =
          some (.word (BitVec.ofNat w (t.envelope wantMin R lo hi).length)) ∧
        (∀ a, a < 2 ^ w → (a < W ∨ (W + 17 ≤ a ∧ a < Q) ∨ (Q + 19 ≤ a ∧ a < Lbase) ∨ base + D * (9 * N) + 3 * N ≤ a) →
          out.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a)) ∧
        k ≤ D * (374 * N + 111) + 3 := by
  intro D N
  obtain ⟨t, built, valid, length, _, _, single⟩ :=
    paddedLowerEnvelopeTree_envelope wantMin R lo hi centers positive nonempty full
  let F : ℕ → List (List (ℝ × (ℝ × ℝ))) := fun r ↦
    (pairMergeEnvelopes wantMin R lo)^[r] ((padCenters centers).map fun p ↦ [(hi, p)])
  have rounds : ∀ r, r < D → F (r + 1) = pairMergeEnvelopes wantMin R lo (F r) :=
    fun r _ ↦ Function.iterate_succ_apply' _ _ _
  have good : ∀ r ≤ D, (F r).length = 2 ^ (D - r) ∧
      ∀ x ∈ F r, x.length ≤ 2 ^ r ∧ ∃ f : ℝ → ℝ, arcEndListValid (representsLowerHeight R f) lo hi x :=
    fun r hr ↦ paddedRound_envelopes wantMin R lo hi centers positive nonempty full r hr
  have fits : Q + 18 < 2 ^ w := by
    have : 0 < 2 ^ D := Nat.two_pow_pos D
    have : D * (9 * 2 ^ D) ≥ 0 := Nat.zero_le _
    omega
  obtain ⟨s0, e0, r6, m0, _⟩ := loadRankArcControl_exec (σ := σ) (slot := Q + 18) (tape := tape)
    (cursor := cursor) 6 7 fits cells.rounds
  obtain ⟨kk, out, run, blocks, keep, cost⟩ :=
    envRounds_core (W := W) (Q := Q) (D := D) (N := N) (B := 9 * N) (base := base) (Lbase := Lbase)
      (wantMin := wantMin) (lo := lo) (R := R) (top := hi) (F := F) (tape := tape) (cursor := cursor)
      rfl rfl positive work lensAbove lensBelow fitsTop rounds good D 0 s0 (by omega)
      (by rw [m0]; simpa using cells) (by rw [m0]; simpa [F] using leaves) r6
  have lenD : (F D).length = 1 := by simpa using (good D le_rfl).1
  obtain ⟨env, hFD⟩ : ∃ env, F D = [env] := by
    match h : F D, lenD with
    | [env], _ => exact ⟨env, rfl⟩
  have envEq : env = t.envelope wantMin R lo hi := by
    have := single
    change some (t.envelope wantMin R lo hi) = (F D).head? at this
    rw [hFD] at this
    exact (Option.some.inj this).symm
  rw [hFD, envEq] at blocks
  obtain ⟨words, lenCell, _⟩ := blocks
  exact ⟨t, built, valid, length, 2 + kk, out, Exec.seqNormal e0 run, words, lenCell,
    fun a aFits h ↦ by rw [keep a aFits h, m0], by omega⟩

#print axioms envRoundsProgram_exec

end BaselineAudit
