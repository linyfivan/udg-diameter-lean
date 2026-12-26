module

public import LeafInitRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def envelopeConstruct (wantMin : Bool) (W T Q : ℕ) : Stmt :=
  .seq (leafInit T) (envRoundsProgram wantMin W Q)

set_option maxHeartbeats 2000000 in
public theorem envelopeConstruct_exec {w W T Q S base Lbase : ℕ} {wantMin : Bool} {lo R hi : ℝ}
    {centers : List (ℝ × ℝ)} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (positive : lo < hi) (nonempty : centers ≠ [])
    (full : ∀ p ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2)
    (workBelow : W + 17 ≤ T) (leafBelow : T + 9 ≤ Q)
    (lensAbove : Q + 19 ≤ Lbase)
    (lensBelow : Lbase + (Nat.clog 2 centers.length + 1) * 2 ^ Nat.clog 2 centers.length ≤ base)
    (fitsTop : base + Nat.clog 2 centers.length * (9 * 2 ^ Nat.clog 2 centers.length) +
      3 * 2 ^ Nat.clog 2 centers.length + 1 < 2 ^ w)
    (srcAbove : base + Nat.clog 2 centers.length * (9 * 2 ^ Nat.clog 2 centers.length) +
      3 * 2 ^ Nat.clog 2 centers.length ≤ S)
    (srcFits : S + 2 * centers.length + 1 < 2 ^ w)
    (leafCells : LeafCells σ.memory T S 2 base (base + 2 ^ Nat.clog 2 centers.length) Lbase
      centers.length hi)
    (srcBase : σ.memory (BitVec.ofNat w (T + 7)) = some (.word (BitVec.ofNat w S)))
    (padCell : σ.memory (BitVec.ofNat w (T + 8)) =
      some (.word (BitVec.ofNat w (2 ^ Nat.clog 2 centers.length - centers.length))))
    (source : SrcCenters σ.memory S 2 centers)
    (roundCells : EnvRoundCells σ.memory Q base (base + 2 ^ Nat.clog 2 centers.length) Lbase
      (9 * 2 ^ Nat.clog 2 centers.length) (2 ^ Nat.clog 2 centers.length)
      (2 ^ Nat.clog 2 centers.length / 2) 1 (Nat.clog 2 centers.length) lo R) :
    let D := Nat.clog 2 centers.length
    let N := 2 ^ D
    ∃ t, paddedLowerEnvelopeTree centers = some t ∧
      isCommonLowerEnvelope wantMin R lo hi centers.toFinset (t.value wantMin R)
        (t.envelope wantMin R lo hi) ∧
      (t.envelope wantMin R lo hi).length ≤ centers.toFinset.card ∧
      ∃ (k : ℕ) (out : Store w),
        Exec tape (envelopeConstruct wantMin W T Q) σ cursor k (.normal out cursor) ∧
        ArcRecordWords out.memory (base + D * (9 * N)) (base + N + D * (9 * N))
          (t.envelope wantMin R lo hi) ∧
        out.memory (BitVec.ofNat w (Lbase + D * N)) =
          some (.word (BitVec.ofNat w (t.envelope wantMin R lo hi).length)) ∧
        (∀ a, a < 2 ^ w → (a < W ∨ (W + 17 ≤ a ∧ a < T) ∨ (T + 9 ≤ a ∧ a < Q) ∨ (Q + 19 ≤ a ∧ a < Lbase) ∨
            base + D * (9 * N) + 3 * N ≤ a) →
          out.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a)) ∧
        k ≤ 65 * N + 17 + (D * (374 * N + 111) + 3) := by
  intro D N
  have eN : N = 2 ^ Nat.clog 2 centers.length := rfl
  have eN2 : N = 2 ^ D := rfl
  have eD : D = Nat.clog 2 centers.length := rfl
  have eDc : D * (374 * N + 111) = Nat.clog 2 centers.length * (374 * 2 ^ Nat.clog 2 centers.length + 111) := rfl
  have eDN : D * (9 * N) = Nat.clog 2 centers.length * (9 * 2 ^ Nat.clog 2 centers.length) := rfl
  have eD1N : (D + 1) * N = (Nat.clog 2 centers.length + 1) * 2 ^ Nat.clog 2 centers.length := rfl
  have nLe : centers.length ≤ N := Nat.le_pow_clog (by decide) _
  have padSum : centers.length + (N - centers.length) = N := by omega
  have hDN : 0 ≤ D * (9 * N) := Nat.zero_le _
  have hLN : N ≤ (D + 1) * N := Nat.le_mul_of_pos_left _ (by omega)
  have hLb : Lbase + (D + 1) * N ≤ base := by rw [eD1N]; exact lensBelow
  have hTop : base + D * (9 * N) + 3 * N + 1 < 2 ^ w := by rw [eDN, eN]; exact fitsTop
  have hSrc : base + D * (9 * N) + 3 * N ≤ S := by rw [eDN, eN]; exact srcAbove
  obtain ⟨k1, s1, run1, leaves, keep1, cost1⟩ :=
    leafInit_exec (tape := tape) (cursor := cursor) (pad := N - centers.length) nonempty
      (by rw [padSum]; omega) srcFits
      (by omega) (by rw [padSum]; omega) (by rw [padSum]) (by rw [padSum]; omega) leafCells srcBase
      padCell source
  rw [padSum] at keep1 cost1
  have leaves' : BlockArray s1.memory base (base + N) Lbase 1
      ((padCenters centers).map fun p ↦ [(hi, p)]) := leaves
  have roundCells1 : EnvRoundCells s1.memory Q base (base + N) Lbase (9 * N) N (N / 2) 1 D lo R :=
    EnvRoundCells.congr (fun i hi' ↦ keep1 (Q + i) (by omega) (by omega)) roundCells
  obtain ⟨t, built, valid, length, k2, out, run2, words, lenCell, keep2, cost2⟩ :=
    envRoundsProgram_exec (W := W) (Q := Q) (wantMin := wantMin) (tape := tape) (cursor := cursor)
      positive nonempty full
      (by omega) lensAbove lensBelow (by rw [← eDN, ← eN]; omega) roundCells1 leaves'
  refine ⟨t, built, valid, length, k1 + k2, out, Exec.seqNormal run1 run2, words, lenCell, ?_, by omega⟩
  intro a aFits h
  rw [keep2 a aFits (by omega), keep1 a aFits (by omega)]

public theorem envelopeConstruct_keeps_source_low_v1 {w S base Lbase g : ℕ} {wantMin : Bool}
    {lo R hi : ℝ} {centers : List (ℝ × ℝ)} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (positive : lo < hi) (nonempty : centers ≠ [])
    (full : ∀ p ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2)
    (dirBelow : 200 < Lbase) (growthAbove : 72 + 19 ≤ g) (growthBelow : g < Lbase)
    (lensBelow : Lbase + (Nat.clog 2 centers.length + 1) * 2 ^ Nat.clog 2 centers.length ≤ base)
    (fitsTop : base + Nat.clog 2 centers.length * (9 * 2 ^ Nat.clog 2 centers.length) +
      3 * 2 ^ Nat.clog 2 centers.length + 1 < 2 ^ w)
    (srcAbove : base + Nat.clog 2 centers.length * (9 * 2 ^ Nat.clog 2 centers.length) +
      3 * 2 ^ Nat.clog 2 centers.length ≤ S)
    (srcFits : S + 2 * centers.length + 1 < 2 ^ w)
    (leafCells : LeafCells σ.memory 60 S 2 base (base + 2 ^ Nat.clog 2 centers.length) Lbase
      centers.length hi)
    (srcBase : σ.memory (BitVec.ofNat w (60 + 7)) = some (.word (BitVec.ofNat w S)))
    (padCell : σ.memory (BitVec.ofNat w (60 + 8)) =
      some (.word (BitVec.ofNat w (2 ^ Nat.clog 2 centers.length - centers.length))))
    (source : SrcCenters σ.memory S 2 centers)
    (roundCells : EnvRoundCells σ.memory 72 base (base + 2 ^ Nat.clog 2 centers.length) Lbase
      (9 * 2 ^ Nat.clog 2 centers.length) (2 ^ Nat.clog 2 centers.length)
      (2 ^ Nat.clog 2 centers.length / 2) 1 (Nat.clog 2 centers.length) lo R) :
    ∃ (k : ℕ) (out : Store w),
      Exec tape (envelopeConstruct wantMin 40 60 72) σ cursor k (.normal out cursor) ∧
      out.memory (BitVec.ofNat w 200) = σ.memory (BitVec.ofNat w 200) ∧
      out.memory (BitVec.ofNat w g) = σ.memory (BitVec.ofNat w g) ∧
      SrcCenters out.memory S 2 centers := by
  obtain ⟨_, _, _, _, k, out, run, _, _, keep, _⟩ :=
    envelopeConstruct_exec (W := 40) (T := 60) (Q := 72) (wantMin := wantMin) (tape := tape)
      (cursor := cursor) positive nonempty full (by omega) (by omega) (by omega) lensBelow fitsTop
      srcAbove srcFits leafCells srcBase padCell source roundCells
  refine ⟨k, out, run, keep 200 (by omega) (by omega), keep g (by omega) (by omega), ?_⟩
  exact SrcCenters.congr_above (lo := S) (fun x hx hS ↦ keep x hx (by omega)) centers S 2 le_rfl
    (by omega) source

#print axioms envelopeConstruct_exec
#print axioms envelopeConstruct_keeps_source_low_v1

end BaselineAudit
