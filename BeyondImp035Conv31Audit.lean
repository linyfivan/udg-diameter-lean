module

public import BeyondImp035PartitionAudit
public import Imp13Conv31Audit
public import Imp12RoundBudgetAudit

namespace BeyondImp035Conv31

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp035Partition

section pieces
variable {n : ℕ}

@[expose] public noncomputable def layerCountUniv35 (ctx : Section74Context n) (L : StaticData74 n)
    (j : ℕ) : ℕ :=
  ∑ p ∈ selected35 ctx L, ∑ s ∈ L.piece p ∩ L.bd,
    (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card

end pieces

section sums

variable {n : ℕ}

public theorem sum_pieceGround35_le (ctx : Section74Context n) (L : StaticData74 n) :
    ∑ p ∈ selected35 ctx L, (pieceGround74 ctx L p).card ≤ n * (selected35 ctx L).card := by
  calc ∑ p ∈ selected35 ctx L, (pieceGround74 ctx L p).card ≤ ∑ _p ∈ selected35 ctx L, n :=
        sum_le_sum fun p _ => (card_le_univ _).trans (by simp)
    _ = n * (selected35 ctx L).card := by rw [sum_const, smul_eq_mul, mul_comm]

public theorem sum_layerCountUniv35_le (ctx : Section74Context n) (L : StaticData74 n) (J : ℕ) :
    ∑ j ∈ range J, layerCountUniv35 ctx L j ≤
      n * ∑ p ∈ selected35 ctx L, (L.piece p ∩ L.bd).card := by
  unfold layerCountUniv35
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [sum_comm, card_eq_sum_ones, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_one]
  exact sum_boundaryInsertions_radius_le ctx s J

public theorem sum_large_boundary_eq35 (ctx : Section74Context n) (L : StaticData74 n) :
    ∑ p ∈ selected35 ctx L, (L.piece p ∩ L.bd).card =
      ((selected35 ctx L).biUnion (fun p => L.piece p ∩ L.bd)).card := by
  refine (card_biUnion ?_).symm
  intro a _ b _ hab
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x ha hb
  exact hab ((L.mem_piece.mp (mem_inter.mp ha).1).symm.trans (L.mem_piece.mp (mem_inter.mp hb).1))

public theorem sum_layerCountUniv35_le_boundary (ctx : Section74Context n) (L : StaticData74 n)
    (J : ℕ) :
    ∑ j ∈ range J, layerCountUniv35 ctx L j ≤
        n * ((selected35 ctx L).biUnion (fun p => L.piece p ∩ L.bd)).card ∧
      ∑ j ∈ range J, layerCountUniv35 ctx L j ≤ n * L.bd.card := by
  have h := sum_layerCountUniv35_le ctx L J
  rw [sum_large_boundary_eq35] at h
  refine ⟨h, h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  exact biUnion_subset.mpr fun p _ => inter_subset_right

end sums

section Prep

variable {n : ℕ}

public theorem c31Ground_spec35 {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (hp : p ∈ selected35 ctx L)
    (cp : Holds m 178 p) (cP : Holds m 235 (regionBase n .piece)) :
    MemSpec c31Ground m fun c m' ↦
      (∀ t : Fin n, Holds m' (regionBase n .piece + t)
        (if t ∈ pieceGround74 ctx L p then 1 else 0)) ∧
      Holds m' 161 (regionBase n .piece) ∧
      Holds m' 172 (pieceGround74 ctx L p).card ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ a < 176 ∨ (regionBase n .piece ≤ a ∧ a < regionBase n .piece + n)) m m' ∧
      c ≤ 57 * n + 185 := by
  obtain ⟨f1, f2, -, -⟩ := c31_piece_facts n
  have hΔ := selected35_delta_le_n st.valid.bd_inj hp
  have bfs : regionBase n .bfsWork ≤ regionBase n .piece :=
    le_trans (Nat.le_add_right _ _) (regionBase_le (by decide))
  have vb : regionBase n .views ≤ regionBase n .piece :=
    le_trans (Nat.le_add_right _ _) (regionBase_le (by decide))
  simp only [Holds] at cp cP
  unfold c31Ground
  mstep copyWordCell_spec (dst := 160) cp
  mstep copyWordCell_spec (dst := 161) (by cell_read)
  have f₀ : FrameOn (fun a ↦ a < 176) m (cellUpdate (cellUpdate m 160
      (.word (BitVec.ofNat _ p))) 161 (.word (BitVec.ofNat _ (regionBase n .piece)))) := by
    vr_frame
  have st₀ := static_of_frame st f₀ fun i h ↦ Or.inl h
  refine MemSpec.mono (piece74RestrictGround_spec st₀ p (by omega) bfs (by omega) (by omega)
    (by unfold Holds; cell_read) (by unfold Holds; cell_read)) ?_
  rintro c m' ⟨outs, cnt, same, keeps, st', hc⟩
  refine ⟨outs, ?_, cnt, st', ?_, by omega⟩
  · unfold Holds
    rw [same 161 (by omega) (by omega) (by omega)]
    cell_read
  · intro i hi hW
    rw [keeps i hi (by omega) (by omega)]
    exact f₀ i hi (by omega)

public theorem c31Prep_spec35 {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {m : Mem (wordWidth 96 n)} {k₁ k₂ : ℕ} {so ta : Fin n ≃ Fin n}
    (st : Static74 m ctx L) (hp : p ∈ selected35 ctx L) (cp : Holds m 178 p)
    (dir : Dir31Extra m n) (hk₁ : k₁ ≤ 72) (hk₂ : k₂ ≤ 72) (c185 : Holds m 185 k₁)
    (c186 : Holds m 186 k₂) (w₁ : ∀ r : Fin n, Holds m (lay31OrdSlot n k₁ + r) (so.symm r))
    (w₂ : ∀ r : Fin n, Holds m (lay31OrdSlot n k₂ + r) (ta.symm r)) :
    MemSpec c31Prep m fun c m' ↦
      PieceScratch74 ctx L p ta m' ∧
      PositionWords (regionBase n .piece + 2 * n)
        ((restrictOrder so (pieceGround74 ctx L p)).map Fin.val) m' ∧
      PositionWords (regionBase n .piece + 3 * n + 1)
        ((restrictOrder ta (pieceGround74 ctx L p)).map Fin.val) m' ∧
      Holds m' 175 (pieceGround74 ctx L p).card ∧ Static74 m' ctx L ∧
      FrameOn (c31PrepW n) m m' ∧ c ≤ 300 * n + 450 := by
  obtain ⟨f1, f2, f3, f4⟩ := c31_piece_facts n
  obtain ⟨s1a, s1b⟩ := c31_ordSlot_facts (n := n) hk₁
  obtain ⟨s2a, s2b⟩ := c31_ordSlot_facts (n := n) hk₂
  have q := quadratic_le_seg n
  have nS : 12 * n + 4 ≤ seg n := by nlinarith
  have cardG : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  have lenS : ((restrictOrder so (pieceGround74 ctx L p)).map Fin.val).length ≤ n := by
    simp [restrictOrder_length, cardG]
  have lenT : ((restrictOrder ta (pieceGround74 ctx L p)).map Fin.val).length ≤ n := by
    simp [restrictOrder_length, cardG]
  obtain ⟨dN0, -, -, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have cP : Holds m 235 (regionBase n .piece) := dB .piece
  have cO : Holds m 215 (lay31Ord n) := dir.2.2.2.2.1
  have vb : regionBase n .views ≤ regionBase n .piece :=
    le_trans (Nat.le_add_right _ _) (regionBase_le (by decide))
  have wfit : ∀ r : Fin n, lay31OrdSlot n k₁ + (r : ℕ) < 2 ^ wordWidth 96 n ∧
      lay31OrdSlot n k₂ + (r : ℕ) < 2 ^ wordWidth 96 n := fun r ↦ by
    have := r.isLt; omega
  unfold c31Prep

  refine MemSpec.bind (c31Ground_spec35 st hp cp cP) ?_
  rintro c₁ m₁ ⟨mem₁, c161, c172, st₁, F₁, hc₁⟩
  have t1 : ∀ {a v : ℕ}, Holds m a v → 176 ≤ a → (a < regionBase n .piece ∨ regionBase n .piece + n ≤ a) →
      a < 2 ^ wordWidth 96 n → Holds m₁ a v := fun h a1 a2 fa ↦
    holds_frame F₁ h fa (by omega)

  refine MemSpec.bind (c31CopyOrd_spec (sel := 185) (k := k₁) (ord := so) ⟨by norm_num, by norm_num⟩
    hk₁ (t1 dN (by norm_num) (by omega) (by omega)) (t1 cP (by norm_num) (by omega) (by omega))
    (t1 cO (by norm_num) (by omega) (by omega)) (t1 c185 (by norm_num) (by omega) (by omega))
    (fun r ↦ t1 (w₁ r) (by omega) (by omega) (wfit r).1)) ?_
  rintro c₂ m₂ ⟨ord₂, F₂, hc₂⟩
  have t2 : ∀ {a v : ℕ}, Holds m₁ a v → (a < 140 ∨ 151 ≤ a) → (a < regionBase n .piece + n ∨ regionBase n .piece + n + n ≤ a) →
      a < 2 ^ wordWidth 96 n → Holds m₂ a v := fun h a1 a2 fa ↦
    holds_frame F₂ h fa (by omega)

  refine MemSpec.bind (c31SetSrc_spec (t2 (t1 dN (by norm_num) (by omega) (by omega))
    (by norm_num) (by omega) (by omega))
    (t2 (t1 cP (by norm_num) (by omega) (by omega)) (by norm_num) (by omega) (by omega))) ?_
  rintro c₃ m₃ ⟨c162, c164, c165, F₃, hc₃⟩
  have t3 : ∀ {a v : ℕ}, Holds m₂ a v → a ≠ 162 → a ≠ 164 → a ≠ 165 →
      a < 2 ^ wordWidth 96 n → Holds m₃ a v := fun h a1 a2 a3 fa ↦
    holds_frame F₃ h fa (by omega)
  have mem₃ : ∀ t : Fin n, Holds m₃ (regionBase n .piece + t) (if t ∈ pieceGround74 ctx L p then 1 else 0) :=
    fun t ↦ by
      have := t.isLt
      exact t3 (t2 (mem₁ t) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
        (by omega)

  refine MemSpec.bind (piece74RestrictRanks_spec (ordSlot := 162) (outSlot := 164) (rankSlot := 165)
    so (pieceGround74 ctx L p) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (t3 (t2 (t1 dN (by norm_num) (by omega) (by omega)) (by norm_num) (by omega) (by omega))
      (by decide) (by decide) (by decide) (by omega) : Holds m₃ 193 n)
    c162 c164 (t3 (t2 c161 (by norm_num) (by omega) (by omega)) (by omega) (by omega) (by omega)
      (by omega)) c165
    (posWords_orderWords fun r ↦ t3 (ord₂ r) (by omega) (by omega) (by omega)
      (by have := r.isLt; omega)) mem₃) ?_
  rintro c₄ m₄ ⟨lam₄, -, same₄, keeps₄, hc₄⟩
  have F₄ : FrameOn (fun a ↦ a < 160 ∨ (regionBase n .piece + 2 * n ≤ a ∧ a < regionBase n .piece + 11 * n + 2)) m₃ m₄ := by
    intro i hi hW
    by_cases h : i < 176
    · exact same₄ i hi (by omega) h
    · exact keeps₄ i hi (by omega) (by omega)
  have t4 : ∀ {a v : ℕ}, Holds m₃ a v → 160 ≤ a → (a < regionBase n .piece + 2 * n ∨ regionBase n .piece + 11 * n + 2 ≤ a) →
      a < 2 ^ wordWidth 96 n → Holds m₄ a v := fun h a1 a2 fa ↦
    holds_frame F₄ h fa (by omega)
  have t123 : ∀ {a v : ℕ}, Holds m a v → 176 ≤ a → a ≠ 185 → (a < regionBase n .piece ∨ regionBase n .piece + 11 * n + 2 ≤ a) →
      a < 2 ^ wordWidth 96 n → Holds m₄ a v := fun h a1 a2 a3 fa ↦
    t4 (t3 (t2 (t1 h a1 (by omega) fa) (by omega) (by omega) fa) (by omega) (by omega) (by omega)
      fa) (by omega) (by omega) fa

  refine MemSpec.bind (c31CopyOrd_spec (sel := 186) (k := k₂) (ord := ta) ⟨by norm_num, by norm_num⟩
    hk₂ (t123 dN (by norm_num) (by norm_num) (by omega) (by omega))
    (t123 cP (by norm_num) (by norm_num) (by omega) (by omega))
    (t123 cO (by norm_num) (by norm_num) (by omega) (by omega))
    (t123 c186 (by norm_num) (by norm_num) (by omega) (by omega))
    (fun r ↦ t123 (w₂ r) (by omega) (by omega) (by omega) (wfit r).2)) ?_
  rintro c₅ m₅ ⟨ord₅, F₅, hc₅⟩
  have t5 : ∀ {a v : ℕ}, Holds m₄ a v → (a < 140 ∨ 151 ≤ a) → (a < regionBase n .piece + n ∨ regionBase n .piece + n + n ≤ a) →
      a < 2 ^ wordWidth 96 n → Holds m₅ a v := fun h a1 a2 fa ↦
    holds_frame F₅ h fa (by omega)

  refine MemSpec.bind (c31SetTgt_spec (t5 (t123 dN (by norm_num) (by norm_num) (by omega)
    (by omega)) (by norm_num) (by omega) (by omega))
    (t5 (t123 cP (by norm_num) (by norm_num) (by omega) (by omega)) (by norm_num) (by omega)
      (by omega))) ?_
  rintro c₆ m₆ ⟨c163, c166, c167, F₆, hc₆⟩
  have t6 : ∀ {a v : ℕ}, Holds m₅ a v → a ≠ 163 → a ≠ 166 → a ≠ 167 →
      a < 2 ^ wordWidth 96 n → Holds m₆ a v := fun h a1 a2 a3 fa ↦
    holds_frame F₆ h fa (by omega)
  have t456 : ∀ {a v : ℕ}, Holds m₃ a v → 160 ≤ a → a ≠ 163 → a ≠ 166 → a ≠ 167 →
      (a < regionBase n .piece + n ∨ regionBase n .piece + 11 * n + 2 ≤ a) → a < 2 ^ wordWidth 96 n → Holds m₆ a v :=
    fun h a1 a2 a3 a4 a5 fa ↦
      t6 (t5 (t4 h a1 (by omega) fa) (by omega) (by omega) fa) a2 a3 a4 fa
  have mem₆ : ∀ t : Fin n, Holds m₆ (regionBase n .piece + t) (if t ∈ pieceGround74 ctx L p then 1 else 0) :=
    fun t ↦ by
      have := t.isLt
      exact t6 (t5 (holds_frame F₄ (mem₃ t) (by omega) (by omega)) (by omega) (by omega)
        (by omega)) (by omega) (by omega) (by omega) (by omega)

  refine MemSpec.bind (piece74RestrictRanks_spec (ordSlot := 163) (outSlot := 166) (rankSlot := 167)
    ta (pieceGround74 ctx L p) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (t456 (t3 (t2 (t1 dN (by norm_num) (by omega) (by omega)) (by norm_num) (by omega) (by omega))
      (by decide) (by decide) (by decide) (by omega) : Holds m₃ 193 n) (by norm_num) (by decide)
      (by decide) (by decide) (by omega) (by omega) : Holds m₆ 193 n)
    c163 c166 (t456 (t3 (t2 c161 (by norm_num) (by omega) (by omega)) (by omega) (by omega)
      (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    c167 (posWords_orderWords fun r ↦ t6 (ord₅ r) (by omega) (by omega) (by omega)
      (by have := r.isLt; omega)) mem₆) ?_
  rintro c₇ m₇ ⟨mu₇, rk₇, same₇, keeps₇, hc₇⟩
  have F₇ : FrameOn (fun a ↦ a < 160 ∨ (regionBase n .piece + 3 * n + 1 ≤ a ∧ a < regionBase n .piece + 5 * n + 2)) m₆ m₇ := by
    intro i hi hW
    by_cases h : i < 176
    · exact same₇ i hi (by omega) h
    · exact keeps₇ i hi (by omega) (by omega)
  have c172₇ : Holds m₇ 172 (pieceGround74 ctx L p).card :=
    holds_frame F₇ (t456 (t3 (t2 c172 (by norm_num) (by omega) (by omega)) (by decide) (by decide)
      (by decide) (by omega)) (by norm_num) (by decide) (by decide) (by decide) (by omega)
      (by omega)) (by omega) (by omega)

  refine MemSpec.mono (copyWordCell_spec (dst := 175) c172₇) ?_
  rintro c m₈ ⟨hc₈, rfl⟩
  have F₈ : FrameOn (fun a ↦ a = 175) m₇ (cellUpdate m₇ 175
      (.word (BitVec.ofNat _ (pieceGround74 ctx L p).card))) := by vr_frame

  have F : FrameOn (c31PrepW n) m (cellUpdate m₇ 175
      (.word (BitVec.ofNat _ (pieceGround74 ctx L p).card))) := by
    unfold c31PrepW
    refine ((((((((F₁.mono ?_).trans (F₂.mono ?_)).trans (F₃.mono ?_)).trans (F₄.mono ?_)).trans
      (F₅.mono ?_)).trans (F₆.mono ?_)).trans (F₇.mono ?_)).trans (F₈.mono ?_)) <;>
      intro i hi <;> omega
  have G48 : FrameOn (fun a ↦ a < 176 ∨ (regionBase n .piece + n ≤ a ∧ a < regionBase n .piece + 2 * n) ∨
      (regionBase n .piece + 3 * n + 1 ≤ a ∧ a < regionBase n .piece + 5 * n + 2)) m₄
      (cellUpdate m₇ 175 (.word (BitVec.ofNat _ (pieceGround74 ctx L p).card))) := by
    refine (((F₅.mono ?_).trans (F₆.mono ?_)).trans (F₇.mono ?_)).trans (F₈.mono ?_) <;>
      intro i hi <;> omega
  have fx : ∀ x : Fin n, regionBase n .piece + 5 * n + 2 + (x : ℕ) < 2 ^ wordWidth 96 n :=
    fun x ↦ by have := x.isLt; omega
  refine ⟨⟨fun t ↦ ?_, fun x ↦ ?_⟩, posWords_frame G48 lam₄ (by simp only [List.length_map, restrictOrder_length]; omega)
    (fun i h1 h2 ↦ by simp only [List.length_map, restrictOrder_length] at h2; omega),
    posWords_frame F₈ mu₇ (by simp only [List.length_map, restrictOrder_length]; omega)
    (fun i h1 h2 ↦ by simp only [List.length_map, restrictOrder_length] at h2; omega), by cell_read [Holds],
    static_of_frame st F (fun i h ↦ by unfold c31PrepW at h; omega), F, by omega⟩
  · have := t.isLt
    show Holds _ (regionBase n .piece + (t : ℕ)) _
    exact holds_frame F₈ (holds_frame F₇ (mem₆ t) (by omega) (by omega)) (by omega) (by omega)
  · have := x.isLt
    show Holds _ (regionBase n .piece + 4 * n + 2 + (x : ℕ)) _
    exact holds_frame F₈ (rk₇ x) (by omega) (by omega)

end Prep

end BeyondImp035Conv31

#print axioms BeyondImp035Conv31.sum_pieceGround35_le
#print axioms BeyondImp035Conv31.sum_layerCountUniv35_le
#print axioms BeyondImp035Conv31.sum_large_boundary_eq35
#print axioms BeyondImp035Conv31.sum_layerCountUniv35_le_boundary
#print axioms BeyondImp035Conv31.c31Ground_spec35
#print axioms BeyondImp035Conv31.c31Prep_spec35
