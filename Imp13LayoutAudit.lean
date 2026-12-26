module

public import Imp12Param31Audit
public import Imp10ShrinkAudit
public import Geom74KeysAudit
public import Round74SpecAudit
import all RealRam

namespace ImproveAudit

open BaselineAudit UDG.Ram

public theorem lay31_pow_le_seg (n : ℕ) {k : ℕ} (hk : k ≤ 79) : 2 ^ 9 * (n + 2) ^ k ≤ seg n := by
  have nP : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  rw [seg_eq]
  set P := 2 ^ Nat.clog 2 (n + 2)
  have P2 : 2 ≤ P := by omega
  calc 2 ^ 9 * (n + 2) ^ k ≤ P ^ 9 * P ^ k :=
        Nat.mul_le_mul (Nat.pow_le_pow_left P2 9) (Nat.pow_le_pow_left nP k)
    _ = P ^ (9 + k) := by rw [← pow_add]
    _ ≤ P ^ 88 := Nat.pow_le_pow_right (by omega) (by omega)

public theorem lay31_cubic_le_seg (n : ℕ) : 512 * (n + 2) ^ 3 ≤ seg n := by
  have := lay31_pow_le_seg n (k := 3) (by norm_num)
  norm_num at this
  exact this

public theorem lay31_seg_pos (n : ℕ) : 0 < seg n := by unfold seg; positivity

public theorem lay31_clog_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self (n := n)).le

public theorem lay31_shrinkS_le (n : ℕ) : shrinkS 25 8 n ≤ n := by
  have := Nat.findGreatest_le (P := fun u => 2 * 25 * u ^ 8 ≤ n) n
  unfold shrinkS shrinkU
  omega

public theorem lay31_n_lt (n : ℕ) : n < 2 ^ wordWidth 96 n := by
  have := low_le_seg n
  have := seg_lt n
  omega

public theorem lay31_sq_facts (n : ℕ) :
    4 ≤ (n + 2) ^ 2 ∧ n + 2 ≤ (n + 2) ^ 2 ∧ 8 ≤ (n + 2) ^ 3 ∧ (n + 2) ^ 2 ≤ (n + 2) ^ 3 := by
  have a : 4 ≤ (n + 2) ^ 2 := by
    rw [sq]; exact le_trans (by norm_num : 4 ≤ 2 * 2) (Nat.mul_le_mul (by omega) (by omega))
  have b : n + 2 ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have c : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have d : 8 ≤ (n + 2) ^ 3 := by
    rw [show (n + 2) ^ 3 = (n + 2) ^ 2 * (n + 2) by ring]
    exact le_trans (by norm_num : 8 ≤ 4 * 2) (Nat.mul_le_mul a (by omega))
  exact ⟨a, b, d, c⟩

@[expose] public def lay31Half (n : ℕ) : ℕ := 256 * (n + 2) ^ 3

public theorem lay31_half_cap (n : ℕ) : 4 * lay31Half n ≤ seg n := by
  have h4 := lay31_pow_le_seg n (k := 4) (by norm_num)
  norm_num at h4
  have m : (n + 2) ^ 3 * 2 ≤ (n + 2) ^ 3 * (n + 2) := Nat.mul_le_mul_left _ (by omega)
  rw [show (n + 2) ^ 3 * (n + 2) = (n + 2) ^ 4 by ring] at m
  unfold lay31Half
  omega

public inductive Region31 where
  | draws | ordRec | ord | repTab | repId | convPos | convTree | convSort | convExc | convEvt

@[expose] public def Region31.index : Region31 → ℕ
  | .draws => 27
  | .ordRec => 28
  | .ord => 29
  | .repTab => 30
  | .repId => 31
  | .convPos => 32
  | .convTree => 33
  | .convSort => 34
  | .convExc => 35
  | .convEvt => 36

@[expose] public def lay31Base (n : ℕ) (r : Region31) : ℕ := segBase n r.index

@[expose] public def lay31Draws (n : ℕ) : ℕ := segBase n 27

@[expose] public def lay31OrdRec (n : ℕ) : ℕ := segBase n 28

@[expose] public def lay31Ord (n : ℕ) : ℕ := segBase n 29

@[expose] public def lay31RepTab (n : ℕ) : ℕ := segBase n 30

@[expose] public def lay31RepId (n : ℕ) : ℕ := segBase n 31

@[expose] public def lay31ConvPos (n : ℕ) : ℕ := segBase n 32

@[expose] public def lay31ConvTree (n : ℕ) : ℕ := segBase n 33

@[expose] public def lay31ConvSort (n : ℕ) : ℕ := segBase n 34

@[expose] public def lay31ConvExc (n : ℕ) : ℕ := segBase n 35

@[expose] public def lay31ConvEvt (n : ℕ) : ℕ := segBase n 36

public theorem lay31Base_named (n : ℕ) :
    lay31Base n .draws = lay31Draws n ∧ lay31Base n .ordRec = lay31OrdRec n ∧
    lay31Base n .ord = lay31Ord n ∧ lay31Base n .repTab = lay31RepTab n ∧
    lay31Base n .repId = lay31RepId n ∧ lay31Base n .convPos = lay31ConvPos n ∧
    lay31Base n .convTree = lay31ConvTree n ∧ lay31Base n .convSort = lay31ConvSort n ∧
    lay31Base n .convExc = lay31ConvExc n ∧ lay31Base n .convEvt = lay31ConvEvt n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem Region31.index_range (r : Region31) : 27 ≤ r.index ∧ r.index ≤ 36 := by
  cases r <;> simp [Region31.index]

public theorem Region31.index_injective : Function.Injective Region31.index := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

public theorem lay31_disjoint {n : ℕ} {r s : Region31} (h : r ≠ s) :
    lay31Base n r + seg n ≤ lay31Base n s ∨ lay31Base n s + seg n ≤ lay31Base n r := by
  have hne : r.index ≠ s.index := fun e ↦ h (Region31.index_injective e)
  rcases Nat.lt_or_gt_of_ne hne with lt | gt
  · exact Or.inl (segBase_le lt)
  · exact Or.inr (segBase_le gt)

public theorem lay31_addr_ne {n a b : ℕ} {r s : Region31} (h : r ≠ s) (ha : a < seg n)
    (hb : b < seg n) : lay31Base n r + a ≠ lay31Base n s + b := by
  rcases lay31_disjoint (n := n) h with d | d <;> omega

public theorem lay31_above_baseline (n : ℕ) (q : Region74) (r : Region31) :
    regionBase n q + seg n ≤ lay31Base n r := by
  have := q.index_lt
  have := r.index_range
  unfold region74Count at *
  exact segBase_le (by omega)

public theorem lay31_above_merge (n : ℕ) (r : Region31) : segBase n 26 + seg n ≤ lay31Base n r :=
  segBase_le (by have := r.index_range; omega)

public theorem lay31_ge_27 (n : ℕ) (r : Region31) : segBase n 27 ≤ lay31Base n r := by
  have := r.index_range
  unfold lay31Base segBase
  exact Nat.mul_le_mul_right _ (by omega)

public theorem lay31_above_low (n : ℕ) (r : Region31) : seg n ≤ lay31Base n r := by
  have := lay31_above_baseline n .lowStack r
  unfold regionBase segBase Region74.index at this
  omega

public theorem lay31_addr_ne_baseline {n a b : ℕ} (q : Region74) (r : Region31) (ha : a < seg n) :
    regionBase n q + a ≠ lay31Base n r + b := by
  have := lay31_above_baseline n q r
  omega

public theorem lay31_addr_ne_merge {n a b : ℕ} (r : Region31) (ha : a < seg n) :
    segBase n 26 + a ≠ lay31Base n r + b := by
  have := lay31_above_merge n r
  omega

public theorem lay31_end_le (n : ℕ) (r : Region31) :
    lay31Base n r + seg n ≤ segBase n 37 ∧ segBase n 37 < 2 ^ wordWidth 96 n := by
  refine ⟨segBase_le (by have := r.index_range; omega), ?_⟩
  simpa using segBase_lt (n := n) (r := 37) (a := 0) (by decide) (lay31_seg_pos n)

public theorem lay31_addr_lt {n a : ℕ} (r : Region31) (ha : a < seg n) :
    lay31Base n r + a < 2 ^ wordWidth 96 n :=
  segBase_lt (by have := r.index_range; omega) ha

public theorem lay31_fits {n a need : ℕ} (r : Region31) (hneed : need ≤ 512 * (n + 2) ^ 3)
    (ha : a < need) : lay31Base n r + a < 2 ^ wordWidth 96 n :=
  lay31_addr_lt r (by have := lay31_cubic_le_seg n; omega)

public theorem lay31Base_lt (n : ℕ) (r : Region31) : lay31Base n r < 2 ^ wordWidth 96 n := by
  simpa using lay31_addr_lt (n := n) (a := 0) r (lay31_seg_pos n)

@[expose] public def lay31K (n : ℕ) : ℕ := 2 * 36 * (5 * p31Delta n + 1) + 1

@[expose] public def lay31D (n : ℕ) : ℕ := Nat.clog 2 n

@[expose] public def lay31S (n : ℕ) : ℕ := shrinkS 25 8 n

@[expose] public def lay31Nu (n : ℕ) : ℕ := lay31K n * lay31D n * lay31S n

@[expose] public def lay31Bits (n : ℕ) : ℕ := Nat.clog 2 (6 * n)

public theorem lay31K_ctx {n : ℕ} (ctx : Section74Context n) (hσ : ctx.σ = 36)
    (hΔ : ctx.Δ = p31Delta n) : 2 * ctx.σ * ctx.rounds + 1 = lay31K n := by
  unfold Section74Context.rounds lay31K
  rw [hσ, hΔ]

public theorem lay31_draws_cells (n : ℕ) :
    lay31Nu n ≤ 433 * (n + 2) ^ 3 ∧ lay31Nu n < seg n := by
  have hK : lay31K n ≤ 433 * (n + 2) := by
    have := p31Delta_le_self n
    unfold lay31K
    omega
  have hD : lay31D n ≤ n + 2 := by have := lay31_clog_le n; unfold lay31D; omega
  have hS : lay31S n ≤ n + 2 := by have := lay31_shrinkS_le n; unfold lay31S; omega
  have b : lay31Nu n ≤ 433 * (n + 2) ^ 3 :=
    calc lay31Nu n ≤ 433 * (n + 2) * (n + 2) * (n + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hK hD) hS
      _ = 433 * (n + 2) ^ 3 := by ring
  have c := lay31_cubic_le_seg n
  have p : 0 < (n + 2) ^ 3 := by positivity
  exact ⟨b, by omega⟩

public theorem lay31_draws_cells_ctx {n : ℕ} (ctx : Section74Context n) (hσ : ctx.σ = 36)
    (hΔ : ctx.Δ = p31Delta n) :
    (2 * ctx.σ * ctx.rounds + 1) * Nat.clog 2 n * shrinkS 25 8 n < seg n := by
  rw [lay31K_ctx ctx hσ hΔ]
  exact (lay31_draws_cells n).2

public theorem lay31Bits_le (n : ℕ) : lay31Bits n ≤ Nat.clog 2 (n + 2) + 3 := by
  have nP : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  unfold lay31Bits
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add]
  omega

public theorem lay31_ordRec_cells (n : ℕ) : 16 * n + 6 * Nat.clog 2 (n + 2) + 512 < seg n := by
  have q := quadratic_le_seg n
  have cl : Nat.clog 2 (n + 2) ≤ n + 2 := lay31_clog_le (n + 2)
  nlinarith

@[expose] public def lay31OrdSlot (n k : ℕ) : ℕ := lay31Ord n + k * (2 * n)

@[expose] public def lay31OrdInv (n k : ℕ) : ℕ := lay31OrdSlot n k + n

@[expose] public def lay31Prev (n : ℕ) : ℕ := lay31OrdSlot n 0

@[expose] public def lay31RoundFrame (n : ℕ) : ℕ := lay31Ord n + 73 * (2 * n)

public theorem lay31_ord_cells (n : ℕ) :
    (∀ k, lay31OrdSlot n k + n = lay31OrdInv n k) ∧
    (∀ k, lay31OrdInv n k + n = lay31OrdSlot n (k + 1)) ∧
    (∀ k, k ≤ 72 → lay31OrdSlot n k + 2 * n ≤ lay31RoundFrame n) ∧
    lay31Prev n = lay31Ord n ∧
    (2 * 36 + 1) * (2 * n) + 64 < seg n := by
  have := quadratic_le_seg n
  unfold lay31Prev lay31OrdInv lay31OrdSlot lay31RoundFrame
  refine ⟨fun _ ↦ rfl, fun k ↦ by ring, fun k hk ↦ ?_, by simp, by nlinarith⟩
  have : k * (2 * n) + 2 * n ≤ 73 * (2 * n) := by nlinarith
  omega

public theorem lay31_ordSlot_le {n k k' : ℕ} (h : k < k') :
    lay31OrdSlot n k + 2 * n ≤ lay31OrdSlot n k' := by
  unfold lay31OrdSlot
  have : k * (2 * n) + 2 * n ≤ k' * (2 * n) := by nlinarith
  omega

public theorem lay31_ordSlot_range {n k N : ℕ} (hk : k ≤ 72) (hN : N ≤ n) :
    seg n ≤ lay31OrdSlot n k ∧ lay31OrdSlot n k + N + n ≤ segBase n 30 := by
  have q := quadratic_le_seg n
  have ab : seg n ≤ segBase n 29 := lay31_above_low n .ord
  have b := segBase_le (n := n) (show 29 < 30 by decide)
  have m : k * (2 * n) ≤ 72 * (2 * n) := Nat.mul_le_mul_right _ hk
  have small : 146 * n < seg n := by nlinarith
  unfold lay31OrdSlot lay31Ord
  omega

@[expose] public def lay31RepTable (n q f : ℕ) : ℕ := lay31RepTab n + f * (q * n)

@[expose] public def lay31RepIdArr (n : ℕ) : ℕ := lay31RepId n

@[expose] public def lay31RepList (n : ℕ) : ℕ := lay31RepId n + n

@[expose] public def lay31RepQ (n : ℕ) : ℕ := lay31RepId n + 2 * n

public theorem lay31_repTab_cells {σ q n : ℕ} (hσ : σ ≤ 36) (hq : q ≤ n) :
    (2 * σ + 1) * q * n ≤ 73 * n ^ 2 ∧ 73 * n ^ 2 < seg n := by
  have qs := quadratic_le_seg n
  refine ⟨?_, by nlinarith⟩
  calc (2 * σ + 1) * q * n ≤ 73 * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) hq) le_rfl
    _ = 73 * n ^ 2 := by ring

public theorem lay31_repTable_range {n q f : ℕ} (hq : q ≤ n) (hf : f < 73) :
    seg n ≤ lay31RepTable n q f ∧ lay31RepTable n q f + q * n < segBase n 31 := by
  have qs := quadratic_le_seg n
  have ab : seg n ≤ segBase n 30 := lay31_above_low n .repTab
  have b := segBase_le (n := n) (show 30 < 31 by decide)
  have cap : (f + 1) * (q * n) ≤ 73 * n ^ 2 := by
    calc (f + 1) * (q * n) ≤ 73 * (n * n) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hq)
      _ = 73 * n ^ 2 := by ring
  have small : 73 * n ^ 2 < seg n := by nlinarith
  have e : lay31RepTable n q f + q * n = segBase n 30 + (f + 1) * (q * n) := by
    unfold lay31RepTable lay31RepTab; ring
  have hP : segBase n 30 ≤ lay31RepTable n q f := by unfold lay31RepTable lay31RepTab; omega
  omega

public theorem lay31_repId_cells (n : ℕ) :
    lay31RepIdArr n + n = lay31RepList n ∧ lay31RepList n + n = lay31RepQ n ∧
    2 * n + 1 < seg n := by
  have := quadratic_le_seg n
  unfold lay31RepIdArr lay31RepList lay31RepQ
  refine ⟨rfl, by ring, by nlinarith⟩

@[expose] public def lay31Pos (n : ℕ) : ℕ := lay31ConvPos n

@[expose] public def lay31ClsLam (n : ℕ) : ℕ := lay31ConvPos n + n

@[expose] public def lay31ClsMu (n : ℕ) : ℕ := lay31ConvPos n + (2 * n + 1)

@[expose] public def lay31ConvPosCells (n : ℕ) : ℕ := n + 2 * (n + 1)

public theorem lay31_convPos_cells (n : ℕ) :
    lay31Pos n + n = lay31ClsLam n ∧ lay31ClsLam n + (n + 1) = lay31ClsMu n ∧
    lay31ClsMu n + (n + 1) = lay31ConvPos n + lay31ConvPosCells n ∧
    lay31ConvPosCells n < seg n := by
  have := quadratic_le_seg n
  unfold lay31Pos lay31ClsLam lay31ClsMu lay31ConvPosCells
  refine ⟨rfl, by ring, by ring, ?_⟩
  nlinarith

@[expose] public def lay31LevelTab (n K : ℕ) : ℕ := lay31ConvTree n + 2 * K

public theorem lay31_treeK_cap {n q M : ℕ} (hq : q ≤ n) (hM : M ≤ n) :
    8 * ((q + 1) * 2 ^ Nat.clog 2 M) + 8 ≤ seg n := by
  have nP : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have hPow : 2 ^ Nat.clog 2 M ≤ 2 ^ Nat.clog 2 (n + 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.clog_mono_right 2 (by omega))
  rw [seg_eq]
  set P := 2 ^ Nat.clog 2 (n + 2)
  have P2 : 2 ≤ P := by omega
  have hK : (q + 1) * 2 ^ Nat.clog 2 M ≤ P * P := Nat.mul_le_mul (by omega) hPow
  have h16 : 16 ≤ P ^ 4 :=
    le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left P2 4)
  have h6 : P ^ 4 * (P * P) ≤ P ^ 88 := by
    rw [show P ^ 4 * (P * P) = P ^ 6 by ring]
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : 1 ≤ P * P := Nat.mul_le_mul (by omega : 1 ≤ P) (by omega : 1 ≤ P)
  have := Nat.mul_le_mul_right (P * P) h16
  omega

@[expose] public def lay31SortHi (n _k : ℕ) : ℕ := lay31ConvSort n

@[expose] public def lay31SortLo (n k : ℕ) : ℕ := lay31ConvSort n + (k + 1)

@[expose] public def lay31SortA (n k : ℕ) : ℕ := lay31ConvSort n + (2 * k + 2)

@[expose] public def lay31SortB (n k : ℕ) : ℕ := lay31ConvSort n + (3 * k + 5)

@[expose] public def lay31SortOut (n k : ℕ) : ℕ := lay31ConvSort n + (4 * k + 7)

@[expose] public def lay31SortOdd (n k : ℕ) : ℕ := lay31ConvSort n + (7 * k + 7)

public theorem lay31_sort_end {n k : ℕ} (hk : 8 * k + 8 ≤ seg n) :
    lay31SortOdd n k + k + 1 ≤ segBase n 35 := by
  have := segBase_le (n := n) (show 34 < 35 by decide)
  unfold lay31SortOdd lay31ConvSort
  omega

@[expose] public def lay31ConvFrame (n : ℕ) : ℕ := lay31ConvExc n

@[expose] public def lay31Stack (n : ℕ) : ℕ := lay31ConvExc n + 64

@[expose] public def lay31ExcList (n : ℕ) : ℕ := lay31ConvExc n + 64 + 4 * (n + 2)

public theorem lay31_convExc_cells (n : ℕ) :
    lay31ConvFrame n + 64 = lay31Stack n ∧ lay31Stack n + 4 * (n + 2) = lay31ExcList n ∧
    64 + 4 * (n + 2) + lay31Half n < seg n := by
  have c := lay31_cubic_le_seg n
  have f := lay31_sq_facts n
  unfold lay31ConvFrame lay31Stack lay31ExcList lay31Half
  refine ⟨rfl, rfl, ?_⟩
  omega

@[expose] public def lay31Events (n : ℕ) : ℕ := lay31ConvEvt n

@[expose] public def lay31DecHead (n : ℕ) : ℕ := lay31ConvEvt n + lay31Half n

@[expose] public def lay31DecRuns (n M : ℕ) : ℕ := lay31DecHead n + 2 * M

public theorem lay31_convEvt_cells (n : ℕ) :
    lay31Events n + lay31Half n = lay31DecHead n ∧
    lay31DecHead n + lay31Half n ≤ lay31ConvEvt n + seg n := by
  have := lay31_half_cap n
  unfold lay31Events lay31DecHead
  omega

@[expose] public def dir31ConvFrame : ℕ := 211

@[expose] public def dir31OrdRec : ℕ := 212

@[expose] public def dir31Draws : ℕ := 213

@[expose] public def dir31RepTab : ℕ := 214

@[expose] public def dir31Ord : ℕ := 215

@[expose] public def dir31D : ℕ := 216

@[expose] public def dir31S : ℕ := 217

@[expose] public def dir31SixN : ℕ := 218

@[expose] public def dir31Bits : ℕ := 219

@[expose] public def dir31Nu : ℕ := 220

@[expose] public def BaselineDirCell (i : ℕ) : Prop := (192 ≤ i ∧ i ≤ 210) ∨ (224 ≤ i ∧ i ≤ 249)

public theorem baselineDirCell_named (r : Region74) :
    BaselineDirCell dir74Relocated ∧ BaselineDirCell dir74N ∧ BaselineDirCell dir74Clog ∧
    BaselineDirCell dir74Seg ∧ BaselineDirCell dir74Delta ∧ BaselineDirCell dir74Width ∧
    BaselineDirCell dir74Rho ∧ BaselineDirCell dir74A ∧ BaselineDirCell dir74Bits ∧
    BaselineDirCell dir74E ∧ BaselineDirCell dir74R0 ∧ BaselineDirCell dir74Rounds ∧
    BaselineDirCell dir74Pieces ∧ BaselineDirCell dir74Bd ∧ BaselineDirCell dir74Groups ∧
    BaselineDirCell dir74Large ∧ BaselineDirCell dir74Ans ∧ BaselineDirCell dir74Small ∧
    BaselineDirCell dir74Disc ∧ BaselineDirCell (dir74Base r) := by
  have := r.index_lt
  unfold region74Count at this
  unfold BaselineDirCell dir74Relocated dir74N dir74Clog dir74Seg dir74Delta dir74Width dir74Rho
    dir74A dir74Bits dir74E dir74R0 dir74Rounds dir74Pieces dir74Bd dir74Groups dir74Large
    dir74Ans dir74Small dir74Disc dir74Base
  omega

public theorem dir31_cells :
    low74Dir < dir31ConvFrame ∧ dir31ConvFrame + 1 = dir31OrdRec ∧
    dir31OrdRec + 1 = dir31Draws ∧ dir31Draws + 1 = dir31RepTab ∧
    dir31RepTab + 1 = dir31Ord ∧ dir31Ord + 1 = dir31D ∧ dir31D + 1 = dir31S ∧
    dir31S + 1 = dir31SixN ∧ dir31SixN + 1 = dir31Bits ∧ dir31Bits + 1 = dir31Nu ∧
    dir31Nu < cstackBase ∧
    ∀ i, dir31ConvFrame ≤ i → i ≤ dir31Nu → ¬ BaselineDirCell i := by
  unfold low74Dir dir31ConvFrame dir31OrdRec dir31Draws dir31RepTab dir31Ord dir31D dir31S
    dir31SixN dir31Bits dir31Nu cstackBase BaselineDirCell
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i h1 h2 ↦ ?_⟩ <;> omega

@[expose] public def Dir31Extra {w : ℕ} (m : Mem w) (n : ℕ) : Prop :=
  m (BitVec.ofNat w dir31ConvFrame) = some (.word (BitVec.ofNat w (lay31ConvFrame n))) ∧
  m (BitVec.ofNat w dir31OrdRec) = some (.word (BitVec.ofNat w (lay31OrdRec n))) ∧
  m (BitVec.ofNat w dir31Draws) = some (.word (BitVec.ofNat w (lay31Draws n))) ∧
  m (BitVec.ofNat w dir31RepTab) = some (.word (BitVec.ofNat w (lay31RepTab n))) ∧
  m (BitVec.ofNat w dir31Ord) = some (.word (BitVec.ofNat w (lay31Ord n))) ∧
  m (BitVec.ofNat w dir31D) = some (.word (BitVec.ofNat w (lay31D n))) ∧
  m (BitVec.ofNat w dir31S) = some (.word (BitVec.ofNat w (lay31S n))) ∧
  m (BitVec.ofNat w dir31SixN) = some (.word (BitVec.ofNat w (6 * n))) ∧
  m (BitVec.ofNat w dir31Bits) = some (.word (BitVec.ofNat w (lay31Bits n))) ∧
  m (BitVec.ofNat w dir31Nu) = some (.word (BitVec.ofNat w (lay31Nu n)))

public theorem Dir31Extra.of_same {w n lo hi : ℕ} {m m' : Mem w} (d : Dir31Extra m n)
    (s : Same lo hi m m') (hlo : lo ≤ 211) (hhi : 221 ≤ hi) (fits : 221 ≤ 2 ^ w) :
    Dir31Extra m' n := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := d
  have rd : ∀ i, 211 ≤ i → i < 221 → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fun i li ui ↦ s.read (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rd dir31ConvFrame (by decide) (by decide)]; exact d1
  · rw [rd dir31OrdRec (by decide) (by decide)]; exact d2
  · rw [rd dir31Draws (by decide) (by decide)]; exact d3
  · rw [rd dir31RepTab (by decide) (by decide)]; exact d4
  · rw [rd dir31Ord (by decide) (by decide)]; exact d5
  · rw [rd dir31D (by decide) (by decide)]; exact d6
  · rw [rd dir31S (by decide) (by decide)]; exact d7
  · rw [rd dir31SixN (by decide) (by decide)]; exact d8
  · rw [rd dir31Bits (by decide) (by decide)]; exact d9
  · rw [rd dir31Nu (by decide) (by decide)]; exact d10

public theorem Dir74.of_keeps31 {w n Δ : ℕ} {m m' : Mem w} (d : Dir74 m n Δ)
    (k : Keeps 0 211 221 m m') (fits : cstackBase ≤ 2 ^ w) : Dir74 m' n Δ := by
  obtain ⟨dn, dc, ds, dd, db⟩ := d
  unfold cstackBase at fits
  have rd : ∀ i, i < 256 → (i < 211 ∨ 221 ≤ i) →
      m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fun i ui h ↦ k.read (by omega) (Nat.zero_le _) h
  refine ⟨?_, ?_, ?_, ?_, fun r ↦ ?_⟩
  · rw [rd dir74N (by decide) (by decide)]; exact dn
  · rw [rd dir74Clog (by decide) (by decide)]; exact dc
  · rw [rd dir74Seg (by decide) (by decide)]; exact ds
  · rw [rd dir74Delta (by decide) (by decide)]; exact dd
  · have := r.index_lt
    unfold region74Count at this
    rw [rd _ (by unfold dir74Base; omega) (by unfold dir74Base; omega)]
    exact db r

public theorem dir31_values_fit (n : ℕ) :
    lay31ConvFrame n < 2 ^ wordWidth 96 n ∧ lay31OrdRec n < 2 ^ wordWidth 96 n ∧
    lay31Draws n < 2 ^ wordWidth 96 n ∧ lay31RepTab n < 2 ^ wordWidth 96 n ∧
    lay31Ord n < 2 ^ wordWidth 96 n ∧ lay31D n < 2 ^ wordWidth 96 n ∧
    lay31S n < 2 ^ wordWidth 96 n ∧ 6 * n < 2 ^ wordWidth 96 n ∧
    lay31Bits n < 2 ^ wordWidth 96 n ∧ lay31Nu n < 2 ^ wordWidth 96 n := by
  have q := quadratic_le_seg n
  have sl := seg_lt n
  have nl := lay31_n_lt n
  have six : 6 * n < 2 ^ wordWidth 96 n := by nlinarith
  have hD : lay31D n ≤ n := lay31_clog_le n
  have hS : lay31S n ≤ n := lay31_shrinkS_le n
  have hb : lay31Bits n ≤ 6 * n := lay31_clog_le (6 * n)
  have hu := (lay31_draws_cells n).2
  exact ⟨lay31Base_lt n .convExc, lay31Base_lt n .ordRec, lay31Base_lt n .draws,
    lay31Base_lt n .repTab, lay31Base_lt n .ord, by omega, by omega, six, by omega, by omega⟩

@[expose] public def low31Scratch : ℕ := 0

@[expose] public def low31Leaf : ℕ := 128

@[expose] public def ctl31Round : ℕ := 176

@[expose] public def ctl31RoundLeft : ℕ := 177

@[expose] public def ctl31Piece : ℕ := 178

@[expose] public def ctl31PieceLeft : ℕ := 179

@[expose] public def ctl31NextCur : ℕ := 180

@[expose] public def ctl31PieceBase : ℕ := 181

@[expose] public def ctl31Item : ℕ := 182

@[expose] public def ctl31ItemLeft : ℕ := 183

@[expose] public def ctl31StartCur : ℕ := 184

@[expose] public def ctl31ConvSrcOrd : ℕ := 185

@[expose] public def ctl31ConvDstOrd : ℕ := 186

@[expose] public def ctl31ConvSrcRow : ℕ := 187

@[expose] public def ctl31ConvDstSlot : ℕ := 188

@[expose] public def ctl31ConvFamily : ℕ := 189

@[expose] public def ctl31ConvCenter : ℕ := 190

@[expose] public def ctl31Leg : ℕ := 191

public theorem ctl31_eq_ctl74 :
    ctl31Round = ctl74Round ∧ ctl31RoundLeft = ctl74RoundLeft ∧ ctl31Piece = ctl74Piece ∧
    ctl31PieceLeft = ctl74PieceLeft ∧ ctl31NextCur = ctl74NextCur ∧
    ctl31PieceBase = ctl74PieceBase ∧ ctl31Item = ctl74Item ∧ ctl31ItemLeft = ctl74ItemLeft ∧
    ctl31StartCur = ctl74StartCur ∧ ctl31Leg = ctl74Spare :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem low31_ordered :
    low31Scratch + 128 = low31Leaf ∧ low31Leaf + 48 = ctl31Round ∧
    ctl31Round + 1 = ctl31RoundLeft ∧ ctl31RoundLeft + 1 = ctl31Piece ∧
    ctl31Piece + 1 = ctl31PieceLeft ∧ ctl31PieceLeft + 1 = ctl31NextCur ∧
    ctl31NextCur + 1 = ctl31PieceBase ∧ ctl31PieceBase + 1 = ctl31Item ∧
    ctl31Item + 1 = ctl31ItemLeft ∧ ctl31ItemLeft + 1 = ctl31StartCur ∧
    ctl31StartCur + 1 = ctl31ConvSrcOrd ∧ ctl31ConvSrcOrd + 1 = ctl31ConvDstOrd ∧
    ctl31ConvDstOrd + 1 = ctl31ConvSrcRow ∧ ctl31ConvSrcRow + 1 = ctl31ConvDstSlot ∧
    ctl31ConvDstSlot + 1 = ctl31ConvFamily ∧ ctl31ConvFamily + 1 = ctl31ConvCenter ∧
    ctl31ConvCenter + 1 = ctl31Leg ∧ ctl31Leg + 1 = low74Dir := by
  decide

public theorem low31_leaf_block {n C c i : ℕ} (lo : low31Leaf ≤ C) (hi : C + c ≤ ctl31Round)
    (li : C ≤ i) (ui : i < C + c) :
    low31Scratch + 128 ≤ i ∧ i < ctl31Round ∧ i < low74Dir ∧ ∀ r : Region31, i < lay31Base n r := by
  have low := low_le_seg n
  unfold low31Leaf ctl31Round low31Scratch low74Dir at *
  refine ⟨by omega, by omega, by omega, fun r ↦ ?_⟩
  have := lay31_above_low n r
  omega

public theorem lay31_repTable_hyps {n q f : ℕ} (hq : q ≤ n) (hf : f < 73) :
    regionBase n .bfsWork + seg n ≤ lay31RepTable n q f ∧
    lay31RepTable n q f + q * n < 2 ^ wordWidth 96 n ∧
    regionBase n .bfsWork + seg n ≤ lay31RepList n ∧
    lay31RepList n + q < 2 ^ wordWidth 96 n ∧
    (lay31RepList n + q ≤ lay31RepTable n q f ∨ lay31RepTable n q f + q * n ≤ lay31RepList n) := by
  have qs := quadratic_le_seg n
  obtain ⟨-, rt⟩ := lay31_repTable_range (n := n) hq hf
  have b4 : regionBase n .bfsWork + seg n ≤ segBase n 30 := segBase_le (by decide)
  have hP : segBase n 30 ≤ lay31RepTable n q f := by unfold lay31RepTable lay31RepTab; omega
  have fit35 := segBase_lt (n := n) (r := 31) (a := n + q) (by decide) (by nlinarith)
  have b31 : segBase n 30 + seg n ≤ segBase n 31 := segBase_le (by decide)
  unfold lay31RepList lay31RepId
  refine ⟨by omega, by omega, by omega, by omega, Or.inr (by omega)⟩

public theorem lay31_fill_hyps {n C : ℕ} (hC : C + 3 ≤ cstackBase) :
    C + 3 ≤ lay31Pos n ∧ lay31Pos n + n < 2 ^ wordWidth 96 n := by
  have q := quadratic_le_seg n
  have ab : seg n ≤ segBase n 32 := lay31_above_low n .convPos
  have fit : segBase n 32 + n < 2 ^ wordWidth 96 n :=
    lay31_addr_lt (n := n) (a := n) .convPos (by nlinarith)
  have low := low_le_seg n
  unfold cstackBase at hC
  unfold lay31Pos lay31ConvPos
  omega

public theorem lay31_sampler_hyps {n C : ℕ} (hC : C + 5 ≤ cstackBase) (hn : 1 ≤ n) :
    C + 5 ≤ lay31Draws n ∧
    lay31Draws n + (lay31K n * lay31D n) * lay31S n < 2 ^ wordWidth 96 n ∧
    lay31Bits n < wordWidth 96 n ∧ 6 * n ≤ 2 ^ lay31Bits n ∧ 0 < 6 * n := by
  have low := low_le_seg n
  have ab : seg n ≤ segBase n 27 := lay31_above_low n .draws
  have fit : segBase n 27 + lay31Nu n < 2 ^ wordWidth 96 n :=
    lay31_addr_lt (n := n) .draws (lay31_draws_cells n).2
  have bl := lay31Bits_le n
  have pos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  unfold cstackBase at hC
  unfold lay31Nu at fit
  unfold lay31Draws
  refine ⟨by omega, fit, ?_, Nat.le_pow_clog (by norm_num) _, by omega⟩
  unfold wordWidth
  omega

public theorem lay31_invPos_hyps {n C k N : ℕ} (hC : C + 6 ≤ cstackBase) (hk : k ≤ 72)
    (hN : N ≤ n) :
    C + 6 ≤ lay31OrdSlot n k ∧ lay31OrdSlot n k + N ≤ lay31Pos n ∧
    lay31Pos n + n < 2 ^ wordWidth 96 n := by
  obtain ⟨a, b⟩ := lay31_ordSlot_range (n := n) hk hN
  have low := low_le_seg n
  have b32 : segBase n 30 ≤ segBase n 32 := by
    have := segBase_le (n := n) (show 30 < 32 by decide); omega
  have fit := (lay31_fill_hyps (n := n) (C := 0) (by unfold cstackBase; omega)).2
  unfold cstackBase at hC
  unfold lay31Pos lay31ConvPos
  refine ⟨by omega, by omega, fit⟩

public theorem lay31_gather_hyps {n G k N : ℕ} (hG : G + 7 ≤ cstackBase) (hk : k ≤ 72)
    (hN : N ≤ n) :
    G + 7 ≤ lay31OrdSlot n k ∧
    lay31OrdSlot n k + N ≤ lay31ClsLam n ∧ lay31OrdSlot n k + N ≤ lay31ClsMu n ∧
    G + 7 ≤ lay31RepIdArr n ∧
    lay31RepIdArr n + n ≤ lay31ClsLam n ∧ lay31RepIdArr n + n ≤ lay31ClsMu n ∧
    lay31ClsLam n + N + 1 < 2 ^ wordWidth 96 n ∧ lay31ClsMu n + N + 1 < 2 ^ wordWidth 96 n := by
  have q := quadratic_le_seg n
  obtain ⟨a, b⟩ := lay31_ordSlot_range (n := n) hk hN
  have low := low_le_seg n
  have b30 : segBase n 30 ≤ segBase n 31 := by
    have := segBase_le (n := n) (show 30 < 31 by decide); omega
  have b31 : segBase n 31 + seg n ≤ segBase n 32 := segBase_le (by decide)
  have f1 : segBase n 32 + (n + N + 1) < 2 ^ wordWidth 96 n :=
    lay31_addr_lt (n := n) (a := n + N + 1) .convPos (by nlinarith)
  have f2 : segBase n 32 + (2 * n + 1 + N + 1) < 2 ^ wordWidth 96 n :=
    lay31_addr_lt (n := n) (a := 2 * n + 1 + N + 1) .convPos (by nlinarith)
  have nn : n < seg n := by nlinarith
  unfold cstackBase at hG
  unfold lay31ClsLam lay31ClsMu lay31ConvPos lay31RepIdArr lay31RepId
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

public theorem lay31_canonTree_hyps {n C q f M K : ℕ} (hC : C + 37 ≤ cstackBase) (hq : q ≤ n)
    (hf : f < 73) (hM : M ≤ n) (hK : 8 * K + 8 ≤ seg n) :
    C + 37 ≤ lay31RepTable n q f ∧
    lay31RepTable n q f + q * M ≤ lay31ConvTree n ∧
    lay31ConvTree n + 2 * K ≤ lay31SortHi n K ∧
    lay31SortHi n K + K + 1 ≤ lay31SortLo n K ∧
    lay31SortLo n K + K + 1 ≤ lay31SortA n K ∧
    lay31SortA n K + K + 3 ≤ lay31SortB n K ∧
    lay31SortB n K + K + 2 ≤ lay31SortOut n K ∧
    lay31SortOut n K + 3 * K < 2 ^ wordWidth 96 n := by
  obtain ⟨a, b⟩ := lay31_repTable_range (n := n) hq hf
  have qM : q * M ≤ q * n := Nat.mul_le_mul_left _ hM
  have low := low_le_seg n
  have b31 : segBase n 31 ≤ segBase n 33 := by
    have := segBase_le (n := n) (show 31 < 33 by decide); omega
  have b33 : segBase n 33 + seg n ≤ segBase n 34 := segBase_le (by decide)
  have e := lay31_sort_end (n := n) hK
  have fit : segBase n 35 < 2 ^ wordWidth 96 n := by
    simpa using segBase_lt (n := n) (r := 35) (a := 0) (by decide) (lay31_seg_pos n)
  unfold cstackBase at hC
  unfold lay31SortOdd at e
  unfold lay31ConvTree lay31SortHi lay31SortLo lay31SortA lay31SortB lay31SortOut lay31ConvSort
  unfold lay31ConvSort at e
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

public theorem lay31_scan_hyps {n D N K H len : ℕ} (hD : D + 25 ≤ cstackBase) (hN : N ≤ n)
    (hK : 8 * K + 8 ≤ seg n) (hH : H ≤ n) (hlen : len ≤ lay31Half n) :
    D + 25 ≤ lay31ClsLam n ∧ D + 25 ≤ lay31ClsMu n ∧
    lay31ClsLam n + N + 1 ≤ lay31ConvTree n ∧ lay31ClsMu n + N + 1 ≤ lay31ConvTree n ∧
    lay31ConvTree n + 2 * K ≤ lay31LevelTab n K ∧
    lay31LevelTab n K + H + 1 ≤ lay31Stack n ∧
    lay31Stack n + 4 * (H + 1) ≤ lay31Events n ∧
    lay31Events n + len < 2 ^ wordWidth 96 n := by
  have q := quadratic_le_seg n
  have sf := lay31_sq_facts n
  have low := low_le_seg n
  have ab : seg n ≤ segBase n 32 := lay31_above_low n .convPos
  have b32 : segBase n 32 + seg n ≤ segBase n 33 := segBase_le (by decide)
  have b33 : segBase n 33 + seg n ≤ segBase n 35 := by
    have := segBase_le (n := n) (show 33 < 35 by decide)
    have := segBase_le (n := n) (show 34 < 35 by decide)
    have := segBase_le (n := n) (show 33 < 34 by decide)
    omega
  have b35 : segBase n 35 + seg n ≤ segBase n 36 := segBase_le (by decide)
  have hc := (lay31_convExc_cells n).2.2
  have half := lay31_half_cap n
  have fit : segBase n 36 + len < 2 ^ wordWidth 96 n :=
    lay31_addr_lt (n := n) (a := len) .convEvt (by omega)
  unfold cstackBase at hD
  unfold lay31LevelTab lay31ClsLam lay31ClsMu lay31ConvPos lay31ConvTree lay31Stack lay31ConvExc
    lay31Events lay31ConvEvt
  refine ⟨by omega, by omega, by omega, by omega, le_rfl, by omega, by omega, fit⟩

public theorem lay31_runsToEvents_hyps {n EB T : ℕ} (hEB : lay31Events n ≤ EB)
    (hT : EB + 2 * T ≤ lay31Events n + lay31Half n) :
    (∀ p len, p + len ≤ segBase n 27 → p + len ≤ EB) ∧ EB + 2 * T < 2 ^ wordWidth 96 n := by
  have g : segBase n 27 ≤ segBase n 36 := lay31_ge_27 n .convEvt
  have half := lay31_half_cap n
  have fit : segBase n 36 + lay31Half n < 2 ^ wordWidth 96 n :=
    lay31_addr_lt (n := n) .convEvt (by have := lay31_seg_pos n; omega)
  unfold lay31Events lay31ConvEvt at *
  exact ⟨fun p len h ↦ by omega, by omega⟩

public theorem lay31_sortOdd_hyps {n C k : ℕ} (hC : C + 25 ≤ cstackBase)
    (hk : 8 * k + 8 ≤ seg n) :
    C + 25 ≤ lay31SortHi n k ∧ C + 25 ≤ lay31SortLo n k ∧
    lay31SortHi n k + k + 1 ≤ lay31SortA n k ∧ lay31SortLo n k + k + 1 ≤ lay31SortA n k ∧
    lay31SortA n k + k + 3 ≤ lay31SortB n k ∧ lay31SortB n k + k + 2 ≤ lay31SortOut n k ∧
    lay31SortOut n k + 3 * k ≤ lay31SortOdd n k ∧
    lay31SortOdd n k + k + 1 < 2 ^ wordWidth 96 n := by
  have low := low_le_seg n
  have ab : seg n ≤ segBase n 34 := lay31_above_low n .convSort
  have e := lay31_sort_end (n := n) hk
  have fit : segBase n 35 < 2 ^ wordWidth 96 n := by
    simpa using segBase_lt (n := n) (r := 35) (a := 0) (by decide) (lay31_seg_pos n)
  unfold cstackBase at hC
  unfold lay31SortOdd lay31ConvSort at e
  unfold lay31SortHi lay31SortLo lay31SortA lay31SortB lay31SortOut lay31SortOdd lay31ConvSort
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

public theorem lay31_expand_hyps {n C k L E : ℕ} (hC : C + 7 ≤ cstackBase)
    (hk : 8 * k + 8 ≤ seg n) (hL : L ≤ k) (hE : E ≤ lay31Half n) :
    C + 7 ≤ lay31SortOdd n k ∧ lay31SortOdd n k + L ≤ lay31ExcList n ∧
    lay31ExcList n + E < 2 ^ wordWidth 96 n := by
  have low := low_le_seg n
  have ab : seg n ≤ segBase n 34 := lay31_above_low n .convSort
  have e := lay31_sort_end (n := n) hk
  have hc := (lay31_convExc_cells n).2.2
  have fit : segBase n 35 + (64 + 4 * (n + 2) + E) < 2 ^ wordWidth 96 n :=
    lay31_addr_lt (n := n) .convExc (by omega)
  unfold cstackBase at hC
  unfold lay31SortOdd lay31ConvSort lay31ExcList lay31ConvExc
  unfold lay31SortOdd lay31ConvSort at e
  refine ⟨by omega, by omega, by omega⟩

public theorem lay31_toggle_hyps {n C k N E : ℕ} (hC : C + 13 ≤ cstackBase) (hk : k ≤ 72)
    (hN : N ≤ n) (hE : E ≤ lay31Half n) :
    C + 13 ≤ lay31ExcList n ∧ C + 13 ≤ lay31OrdSlot n k ∧ C + 13 ≤ lay31Pos n ∧
    lay31ExcList n + E ≤ lay31Events n ∧ lay31OrdSlot n k + N ≤ lay31Events n ∧
    lay31Pos n + n ≤ lay31Events n ∧ lay31Events n + 2 * E < 2 ^ wordWidth 96 n := by
  have q := quadratic_le_seg n
  have low := low_le_seg n
  obtain ⟨a, b⟩ := lay31_ordSlot_range (n := n) hk hN
  have hc := (lay31_convExc_cells n).2.2
  have half := lay31_half_cap n
  have b30 : segBase n 30 ≤ segBase n 35 := by
    have := segBase_le (n := n) (show 30 < 35 by decide); omega
  have b32 : segBase n 32 + seg n ≤ segBase n 36 := by
    have := segBase_le (n := n) (show 32 < 36 by decide); omega
  have ab : seg n ≤ segBase n 32 := lay31_above_low n .convPos
  have b35 : segBase n 35 + seg n ≤ segBase n 36 := segBase_le (by decide)
  have fit : segBase n 36 + 2 * E < 2 ^ wordWidth 96 n :=
    lay31_addr_lt (n := n) .convEvt (by omega)
  have nn : n < seg n := by nlinarith
  unfold cstackBase at hC
  unfold lay31ExcList lay31ConvExc lay31Pos lay31ConvPos lay31Events lay31ConvEvt
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fit⟩

public theorem lay31_decode_hyps {n C k L M : ℕ} (hC : C + 13 ≤ cstackBase)
    (hk : 8 * k + 8 ≤ seg n) (hL : L ≤ k) (hout : 2 * M + 3 * (L / 2) ≤ lay31Half n) :
    C + 13 ≤ lay31SortOdd n k ∧ lay31SortOdd n k + L ≤ lay31DecHead n ∧
    lay31DecHead n + 2 * M ≤ lay31DecRuns n M ∧
    lay31DecRuns n M + 3 * (L / 2) < 2 ^ wordWidth 96 n := by
  have low := low_le_seg n
  have ab : seg n ≤ segBase n 34 := lay31_above_low n .convSort
  have e := lay31_sort_end (n := n) hk
  have b35 : segBase n 35 + seg n ≤ segBase n 36 := segBase_le (by decide)
  have half := lay31_half_cap n
  have fit : segBase n 36 + (lay31Half n + 2 * M + 3 * (L / 2)) < 2 ^ wordWidth 96 n :=
    lay31_addr_lt (n := n) .convEvt (by omega)
  unfold cstackBase at hC
  unfold lay31SortOdd lay31ConvSort at e
  unfold lay31SortOdd lay31ConvSort lay31DecRuns lay31DecHead lay31ConvEvt
  refine ⟨by omega, by omega, le_rfl, by omega⟩

public theorem lay31_copy_src_above (n M : ℕ) (q : Region74) :
    regionBase n q + seg n ≤ lay31DecHead n ∧ lay31DecHead n ≤ lay31DecRuns n M := by
  have h : regionBase n q + seg n ≤ segBase n 36 := lay31_above_baseline n q .convEvt
  unfold lay31DecRuns lay31DecHead lay31ConvEvt
  omega

#print axioms lay31_pow_le_seg
#print axioms lay31_cubic_le_seg
#print axioms lay31_seg_pos
#print axioms lay31_clog_le
#print axioms lay31_shrinkS_le
#print axioms lay31_n_lt
#print axioms lay31_sq_facts
#print axioms lay31_half_cap
#print axioms lay31Base_named
#print axioms Region31.index_range
#print axioms Region31.index_injective
#print axioms lay31_disjoint
#print axioms lay31_addr_ne
#print axioms lay31_above_baseline
#print axioms lay31_above_merge
#print axioms lay31_ge_27
#print axioms lay31_above_low
#print axioms lay31_addr_ne_baseline
#print axioms lay31_addr_ne_merge
#print axioms lay31_end_le
#print axioms lay31_addr_lt
#print axioms lay31_fits
#print axioms lay31Base_lt
#print axioms lay31K_ctx
#print axioms lay31_draws_cells
#print axioms lay31_draws_cells_ctx
#print axioms lay31Bits_le
#print axioms lay31_ordRec_cells
#print axioms lay31_ord_cells
#print axioms lay31_ordSlot_le
#print axioms lay31_ordSlot_range
#print axioms lay31_repTab_cells
#print axioms lay31_repTable_range
#print axioms lay31_repId_cells
#print axioms lay31_convPos_cells
#print axioms lay31_treeK_cap
#print axioms lay31_sort_end
#print axioms lay31_convExc_cells
#print axioms lay31_convEvt_cells
#print axioms baselineDirCell_named
#print axioms dir31_cells
#print axioms Dir31Extra.of_same
#print axioms Dir74.of_keeps31
#print axioms dir31_values_fit
#print axioms ctl31_eq_ctl74
#print axioms low31_ordered
#print axioms low31_leaf_block
#print axioms lay31_repTable_hyps
#print axioms lay31_fill_hyps
#print axioms lay31_sampler_hyps
#print axioms lay31_invPos_hyps
#print axioms lay31_gather_hyps
#print axioms lay31_canonTree_hyps
#print axioms lay31_scan_hyps
#print axioms lay31_runsToEvents_hyps
#print axioms lay31_sortOdd_hyps
#print axioms lay31_expand_hyps
#print axioms lay31_toggle_hyps
#print axioms lay31_decode_hyps
#print axioms lay31_copy_src_above

end ImproveAudit
