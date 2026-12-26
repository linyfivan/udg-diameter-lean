module

public import Imp13DriverAudit
public import BeyondImp035FlagsAudit

namespace BeyondImp035Driver31

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp035Partition BeyondImp035Flags

@[expose] public def dr35Body (pieceProg : Stmt) : Stmt :=
  .seq rdFlag35 (.seq (iteCell 150 skipStmt (dr31Large pieceProg))
    (.seq (addConstCell 178 178 1) (subConstCell 179 179 1)))

@[expose] public def round35DriverOf (viewsProg pieceProg : Stmt) : Stmt :=
  .seq viewsProg (.seq rdInit (.seq (whileCell 179 (dr35Body pieceProg)) dr31Handoff))

public theorem dr35Body_swap (pieceProg : Stmt) : ∃ tail : Stmt,
    dr31Body pieceProg = .seq rdFlag tail ∧ dr35Body pieceProg = .seq rdFlag35 tail :=
  ⟨_, rfl, rfl⟩

public theorem round35DriverOf_swap (viewsProg pieceProg : Stmt) : ∃ F : Stmt → Stmt,
    round31DriverOf viewsProg pieceProg = F (dr31Body pieceProg) ∧
      round35DriverOf viewsProg pieceProg = F (dr35Body pieceProg) :=
  ⟨fun b ↦ .seq viewsProg (.seq rdInit (.seq (whileCell 179 b) dr31Handoff)), rfl, rfl⟩

section start
variable {n : ℕ}

public theorem dr_rdStart_spec35 {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {p : Fin L.count} {ord : Fin n ≃ Fin n}
    (st : Static74 m ctx L) (ow : PositionWords (regionBase n .views + n) (orderWords ord) m)
    (hp : p ∈ selected35 ctx L) (c178 : Holds m 178 p) :
    MemSpec rdStart m fun k m' ↦
      RowList74 m' (regionBase n .persist + (n + 1)) (L.pieceRows74 p
        (startRow74 ord (pieceGround74 ctx L p) ctx.E ctx.Δ)) ∧
      Holds m' 181 (regionBase n .persist + (n + 1)) ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ a < 176 ∨ a = 181 ∨
        (regionBase n .persist ≤ a ∧ a < regionBase n .persist + seg n) ∨
        (regionBase n .piece ≤ a ∧ a < regionBase n .piece + seg n)) m m' ∧
      k ≤ 133 * n + 185 * (L.piece p).card + 600 := by
  have hbig := word_big n
  have q := quadratic_le_seg n
  have fit := segments_fit n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  have hΔ := selected35_delta_le_n st.valid.bd_inj hp
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have bw : regionBase n .bfsWork = 4 * seg n := rfl
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  have d193 : Holds m 193 n := dN
  have d235 : Holds m 235 (regionBase n .piece) := dB .piece
  have d232 : Holds m 232 (regionBase n .views) := dB .views
  have d233 : Holds m 233 (regionBase n .persist) := dB .persist
  have pc := p.isLt
  have cN := st.valid.count_le
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  set W : ℕ → Prop := fun a ↦ a < 176 ∨ a = 181 ∨
    (regionBase n .persist ≤ a ∧ a < regionBase n .persist + seg n) ∨
    (regionBase n .piece ≤ a ∧ a < regionBase n .piece + seg n) with hW
  unfold rdStart
  mstep copyWordCell_spec (src := 178) (dst := 160) c178
  mstep copyWordCell_spec (src := 235) (dst := 161) (by cell_read)
  refine rd_named fun m₁ hm₁ ↦ ?_
  have F₁ : FrameOn W m m₁ := by rw [hm₁]; vr_frame
  have st₁ := pc_static st F₁ (fun a h ↦ by simp only [hW] at h; omega)
  refine MemSpec.bind (piece74RestrictGround_spec (memBase := regionBase n .piece) st₁ p
    (by omega) (by omega) (by omega) (by omega) (by rw [hm₁]; vr_read)
    (by rw [hm₁]; vr_read)) ?_
  rintro k₂ m₂ ⟨mem₂, -, s₂, kp₂, -, ck₂⟩
  have F₂ : FrameOn W m m₂ := F₁.trans ((rd_frame_keeps kp₂).mono fun a h ↦ by
    simp only [hW]; omega)
  have h161 : Holds m₂ 161 (regionBase n .piece) :=
    holds_of_same74 s₂ (by rw [hm₁]; vr_read) (by omega) (by norm_num) (by norm_num)
  have e193 : Holds m₂ 193 n := rd_hold F₂ d193 (by omega) (by simp only [hW]; omega)
  have e232 : Holds m₂ 232 (regionBase n .views) :=
    rd_hold F₂ d232 (by omega) (by simp only [hW]; omega)
  have e235 : Holds m₂ 235 (regionBase n .piece) :=
    rd_hold F₂ d235 (by omega) (by simp only [hW]; omega)
  mstep order74AddCells_spec (dst := 162) (aSlot := 232) (bSlot := 193)
    (a := regionBase n .views) (b := n) e232 e193
  mstep order74AddCells_spec (dst := 164) (aSlot := 235) (bSlot := 193)
    (a := regionBase n .piece) (b := n) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 165) (aSlot := 164) (bSlot := 193) (mult := 1)
    (a := regionBase n .piece + n) (b := n) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 165) (aSlot := 165) (k := 1)
    (a := regionBase n .piece + n + 1 * n) (by cell_read)
  refine rd_named fun m₃ hm₃ ↦ ?_
  have F₃ : FrameOn W m₂ m₃ := by rw [hm₃]; vr_frame
  have F₃' := F₂.trans F₃
  refine MemSpec.bind (piece74RestrictRanks_spec (w := wordWidth 96 n)
    (order := ord) (ground := pieceGround74 ctx L p)
    (ordSlot := 162) (outSlot := 164) (rankSlot := 165) (ordBase := regionBase n .views + n)
    (outBase := regionBase n .piece + n) (memBase := regionBase n .piece)
    (rankBase := regionBase n .piece + n + 1 * n + 1) (m := m₃) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (rd_hold (a := 193) F₃' d193 (by omega) (by simp only [hW]; omega))
    (by rw [hm₃]; vr_read) (by rw [hm₃]; vr_read)
    (by rw [hm₃]; vr_read h161)
    (by rw [hm₃]; vr_read)
    (fun i hi ↦ by
      have hi' : i < n := by simpa [orderWords] using hi
      exact (F₃'.read (by omega) (by simp only [hW]; omega)).trans (ow i hi))
    (fun x ↦ by have := x.isLt; rw [hm₃]; vr_read (mem₂ x))) ?_
  rintro k₄ m₄ ⟨-, ranks₄, s₄, kp₄, ck₄⟩
  have F₄ : FrameOn W m m₄ := F₃'.trans ((rd_frame_keeps kp₄).mono fun a h ↦ by
    simp only [hW]; omega)
  have mem₄ : ∀ x : Fin n, Holds m₄ (regionBase n .piece + x)
      (if x ∈ pieceGround74 ctx L p then 1 else 0) := fun x ↦ by
    have := x.isLt
    refine (kp₄.read (by omega) (by omega) (Or.inl (by omega))).trans ?_
    rw [hm₃]
    vr_read (mem₂ x)
  have f165 : Holds m₄ 165 (regionBase n .piece + n + 1 * n + 1) :=
    holds_of_same74 s₄ (by rw [hm₃]; vr_read) (by omega) (by norm_num) (by norm_num)
  have f193 : Holds m₄ 193 n := rd_hold F₄ d193 (by omega) (by simp only [hW]; omega)
  have f233 : Holds m₄ 233 (regionBase n .persist) :=
    rd_hold F₄ d233 (by omega) (by simp only [hW]; omega)
  have f235 : Holds m₄ 235 (regionBase n .piece) :=
    rd_hold F₄ d235 (by omega) (by simp only [hW]; omega)
  have f178 : Holds m₄ 178 p := rd_hold F₄ c178 (by omega) (by simp only [hW]; omega)
  mstep addConstCell_spec (dst := 157) (aSlot := 193) (k := 1) (a := n) f193
  mstep order74AddCells_spec (dst := 181) (aSlot := 233) (bSlot := 157)
    (a := regionBase n .persist) (b := n + 1) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (src := 181) (dst := 132) (by cell_read)
  mstep copyWordCell_spec (src := 178) (dst := 140) (by cell_read)
  mstep copyWordCell_spec (src := 235) (dst := 141) (by cell_read)
  mstep copyWordCell_spec (src := 165) (dst := 142) (by cell_read)
  refine rd_named fun m₅ hm₅ ↦ ?_
  have F₅ : FrameOn W m₄ m₅ := by rw [hm₅]; vr_frame
  have F₅' := F₄.trans F₅
  have st₅ := pc_static st F₅' (fun a h ↦ by simp only [hW] at h; omega)
  have cells := start74_cells_le L p ord (pieceGround74 ctx L p) ctx.E ctx.Δ
  refine MemSpec.mono (start74Table_persistRegion (a := n + 1)
    (memBase := regionBase n .piece) (rankBase := regionBase n .piece + n + 1 * n + 1) st₅ p
    ord hΔ (by omega) le_rfl (by omega) (by omega) (by omega)
    (by rw [hm₅]; vr_read) (by rw [hm₅]; vr_read) (by rw [hm₅]; vr_read)
    (by rw [hm₅]; vr_read)
    (fun x ↦ by have := x.isLt; rw [hm₅]; vr_read (mem₄ x))
    (fun x ↦ by
      have := x.isLt
      have h := ranks₄ x
      rw [hm₅]
      simp (disch := omega) only [Holds, cellUpdate_other]
      exact h)) ?_
  rintro k₆ m₆ ⟨lst, kp₆, s0₆, s160₆, st₆, ck₆⟩
  have F₆ : FrameOn W m m₆ := F₅'.trans ((rd_frame_keeps_same kp₆ s0₆).mono fun a h ↦ by
    simp only [hW]; unfold pieceGround74 at cells; omega)
  exact ⟨lst, holds_of_same74 s160₆ (by rw [hm₅]; vr_read) (by omega) (by norm_num)
    (by norm_num), st₆, F₆, by omega⟩

end start

section main
variable {n : ℕ}

public theorem dr_glue_sum_le35 (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ) :
    ∑ q ∈ selected35 ctx L, rdGlue31 L j q ≤ (selected35 ctx L).card * (1000 * (n + 1)) := by
  calc ∑ q ∈ selected35 ctx L, rdGlue31 L j q
      ≤ ∑ q ∈ selected35 ctx L, 1000 * (n + 1) := Finset.sum_le_sum fun q _ ↦ by
          have : (L.piece q).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
          unfold rdGlue31
          split_ifs <;> omega
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

public theorem dr_cost_glue35 {kI kH G C N σ l large : ℕ} (hI : kI ≤ 13) (hH : kH ≤ 72 * N + 200)
    (hG : G ≤ large * (1000 * (N + 1))) (hC : C ≤ N) :
    kI + 3 + kH + G + 101 * C ≤ 1000 * ((l + 1) * ((σ + 1) * (N + 1) * (large + 1))) := by
  have e : (l + 1) * ((σ + 1) * (N + 1) * (large + 1)) =
      ((l + 1) * (σ + 1)) * ((N + 1) * (large + 1)) := by ring
  have h1 : 1 ≤ (l + 1) * (σ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : (N + 1) * (large + 1) ≤ ((l + 1) * (σ + 1)) * ((N + 1) * (large + 1)) :=
    Nat.le_mul_of_pos_left _ h1
  have h3 : (N + 1) * (large + 1) = large * (N + 1) + (N + 1) := by ring
  have h4 : large * (1000 * (N + 1)) = 1000 * (large * (N + 1)) := by ring
  rw [e]
  generalize ((l + 1) * (σ + 1)) * ((N + 1) * (large + 1)) = Y at h2 ⊢
  rw [h3] at h2
  rw [h4] at hG
  omega

end main

end BeyondImp035Driver31

#print axioms BeyondImp035Driver31.dr35Body_swap
#print axioms BeyondImp035Driver31.round35DriverOf_swap
#print axioms BeyondImp035Driver31.dr_rdStart_spec35
#print axioms BeyondImp035Driver31.dr_glue_sum_le35
#print axioms BeyondImp035Driver31.dr_cost_glue35
