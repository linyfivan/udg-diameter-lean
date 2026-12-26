module

public import Static74Audit
public import Bfs74SpecAudit
public import View74RowsAudit

namespace BaselineAudit
open UDG.Ram

theorem dir_read_except_ans {w : ℕ} {m m' : Mem w}
    (lo : Same low74Dir dir74Ans m m') (hi : Same (dir74Ans + 1) cstackBase m m')
    (fits : cstackBase ≤ 2 ^ w) {i : ℕ} (li : low74Dir ≤ i) (ui : i < cstackBase)
    (ne : i ≠ dir74Ans) : m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) := by
  unfold low74Dir dir74Ans cstackBase at *
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact lo.read (by omega) li h
  · exact hi.read (by omega) h ui

public theorem Dir74.of_same_except_ans {w n Δ : ℕ} {m m' : Mem w} (d : Dir74 m n Δ)
    (lo : Same low74Dir dir74Ans m m') (hi : Same (dir74Ans + 1) cstackBase m m')
    (fits : cstackBase ≤ 2 ^ w) : Dir74 m' n Δ := by
  obtain ⟨dn, dc, ds, dd, db⟩ := d
  have rd : ∀ i, low74Dir ≤ i → i < cstackBase → i ≠ dir74Ans →
      m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fun i li ui ne ↦ dir_read_except_ans lo hi fits li ui ne
  refine ⟨?_, ?_, ?_, ?_, fun r ↦ ?_⟩
  · rw [rd _ (by decide) (by decide) (by decide)]; exact dn
  · rw [rd _ (by decide) (by decide) (by decide)]; exact dc
  · rw [rd _ (by decide) (by decide) (by decide)]; exact ds
  · rw [rd _ (by decide) (by decide) (by decide)]; exact dd
  · have := r.index_lt
    unfold region74Count at this
    rw [rd _ (by unfold dir74Base low74Dir; omega) (by unfold dir74Base cstackBase; omega)
      (by unfold dir74Base dir74Ans; omega)]
    exact db r

public theorem Dir74Static.of_same_except_ans {w : ℕ} {m m' : Mem w} {n : ℕ}
    {ctx : Section74Context n} {L : StaticData74 n} (d : Dir74Static m ctx L)
    (lo : Same low74Dir dir74Ans m m') (hi : Same (dir74Ans + 1) cstackBase m m')
    (fits : cstackBase ≤ 2 ^ w) : Dir74Static m' ctx L := by
  have dr : ∀ a v, low74Dir ≤ a → a < cstackBase → a ≠ dir74Ans → Holds m a v →
      Holds m' a v :=
    fun a v la ua ne hv ↦ (dir_read_except_ans lo hi fits la ua ne).trans hv
  exact ⟨d.dir.of_same_except_ans lo hi fits,
    dr _ _ (by decide) (by decide) (by decide) d.width,
    dr _ _ (by decide) (by decide) (by decide) d.rho,
    dr _ _ (by decide) (by decide) (by decide) d.A,
    dr _ _ (by decide) (by decide) (by decide) d.bits,
    dr _ _ (by decide) (by decide) (by decide) d.E,
    dr _ _ (by decide) (by decide) (by decide) d.r0,
    dr _ _ (by decide) (by decide) (by decide) d.rounds,
    dr _ _ (by decide) (by decide) (by decide) d.pieces,
    dr _ _ (by decide) (by decide) (by decide) d.bdCount,
    dr _ _ (by decide) (by decide) (by decide) d.groups,
    dr _ _ (by decide) (by decide) (by decide) d.large,
    dr _ _ (by decide) (by decide) (by decide) d.small⟩

namespace Static74

variable {w : ℕ} {m : Mem w} {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem of_dirs {m' : Mem w} (h : Static74 m ctx L) (fits : regionBase n .bfsWork ≤ 2 ^ w)
    (dirs : Dir74Static m' ctx L)
    (inp : Same (regionBase n .input) (regionBase n .table) m m')
    (st : Same (regionBase n .staticData) (regionBase n .bfsWork) m m') : Static74 m' ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have two : 2 * n + 2 ≤ seg n := by
    have q := quadratic_le_seg n
    nlinarith
  obtain ⟨cN, bN, gN⟩ := h.sizes
  have sr : ∀ a v, regionBase n .staticData ≤ a → a < regionBase n .bfsWork →
      Holds m a v → Holds m' a v :=
    fun a v la ua hv ↦ hv.of_same st (by omega) la ua
  have vec : ∀ k i v, k < 44 → i ≤ n →
      Holds m (regionBase n .staticData + stVec n k + i) v →
      Holds m' (regionBase n .staticData + stVec n k + i) v := fun k i v hk hi hv ↦
    sr _ _ (by omega) (by have := static74_cell_lt (stVec_lt (n := n) hk hi); omega) hv
  refine ⟨h.paper, dirs, h.valid, h.E_eq, ⟨?_, fun j hj ↦ ?_⟩,
    fun v ↦ vec 0 v _ (by norm_num) v.isLt.le (h.kind v),
    fun v ↦ vec 1 v _ (by norm_num) v.isLt.le (h.pieceOf v),
    fun v ↦ vec 2 v _ (by norm_num) v.isLt.le (h.bdIdx v),
    fun v ↦ vec 3 v _ (by norm_num) v.isLt.le (h.member v),
    fun v ↦ vec 4 v _ (by norm_num) v.isLt.le (h.memberPos v),
    fun v ↦ vec 5 v _ (by norm_num) v.isLt.le (h.grpOf v),
    fun i ↦ vec 6 i _ (by norm_num) (i.isLt.trans_le bN).le (h.bdList i),
    fun p ↦ vec 7 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pStart p),
    fun p ↦ vec 8 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pSize p),
    fun p ↦ vec 9 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pRep p),
    fun p ↦ vec 10 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pRepIdx p),
    fun p ↦ vec 11 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pEcc p),
    fun p ↦ vec 12 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pFlags p),
    fun p ↦ vec 13 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pBdStart p),
    fun p ↦ vec 14 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pBdCount p),
    fun p ↦ vec 15 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pGrpStart p),
    fun p ↦ vec 16 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pGrpCount p),
    fun g ↦ vec 17 g _ (by norm_num) (g.isLt.trans_le gN).le (h.grpStart g),
    fun g ↦ vec 18 g _ (by norm_num) (g.isLt.trans_le gN).le (h.grpSize g),
    fun g o ↦ vec (19 + o) g _ (by have := o.isLt; omega) (g.isLt.trans_le gN).le (h.grpNbr g o),
    fun i t ↦ sr _ _ (by omega)
      (by have := static74_cell_lt (stD_cell_lt (i.isLt.trans_le bN) t.isLt); omega) (h.dist i t),
    fun i ↦ ?_,
    fun i r hr ↦ sr _ _ (by omega)
      (by have := static74_cell_lt (stO_cell_lt (i.isLt.trans_le bN) hr); omega) (h.layer i r hr)⟩
  · exact (inp.read (by omega) le_rfl (by omega)).trans h.input.size
  · exact (inp.read (by omega) (by omega) (by omega)).trans (h.input.coords j hj)
  · obtain ⟨ord, so, cells⟩ := h.byDist i
    refine ⟨ord, so, fun q hq ↦ sr _ _ (by omega) ?_ (cells q hq)⟩
    have hq' : q < n := so.length ▸ hq
    have := static74_cell_lt (stL_cell_lt (i.isLt.trans_le bN) hq')
    omega

public theorem of_same_except_ans {m' : Mem w} (h : Static74 m ctx L)
    (fits : regionBase n .bfsWork ≤ 2 ^ w)
    (lo : Same low74Dir dir74Ans m m') (hi : Same (dir74Ans + 1) cstackBase m m')
    (inp : Same (regionBase n .input) (regionBase n .table) m m')
    (st : Same (regionBase n .staticData) (regionBase n .bfsWork) m m') : Static74 m' ctx L := by
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have cs : cstackBase ≤ 2 ^ w := by unfold cstackBase; omega
  exact h.of_dirs fits (h.dirs.of_same_except_ans lo hi cs) inp st

public theorem of_frameOn {m' : Mem w} {W : ℕ → Prop} (h : Static74 m ctx L)
    (fits : regionBase n .bfsWork ≤ 2 ^ w) (f : FrameOn W m m')
    (dir : ∀ i, low74Dir ≤ i → i < cstackBase → i ≠ dir74Ans → ¬ W i)
    (inp : ∀ i, regionBase n .input ≤ i → i < regionBase n .table → ¬ W i)
    (st : ∀ i, regionBase n .staticData ≤ i → i < regionBase n .bfsWork → ¬ W i) :
    Static74 m' ctx L :=
  h.of_same_except_ans fits
    (f.same fun i li ui ↦ dir i li (by unfold dir74Ans at ui; unfold cstackBase; omega)
      (by omega))
    (f.same fun i li ui ↦ dir i (by unfold dir74Ans at li; unfold low74Dir; omega) ui
      (by omega))
    (f.same inp) (f.same st)

public theorem cellUpdate_ans (h : Static74 m ctx L) (fits : regionBase n .bfsWork ≤ 2 ^ w)
    (v : Value w) : Static74 (BaselineAudit.cellUpdate m dir74Ans v) ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  refine h.of_frameOn (W := fun a ↦ a = dir74Ans) fits
    ((FrameOn.refl _ m).update (by unfold dir74Ans; omega) rfl)
    (fun i _ _ ne e ↦ ne e) (fun i li _ e ↦ ?_) (fun i li _ e ↦ ?_)
  · subst e; unfold dir74Ans at li; omega
  · subst e; unfold dir74Ans at li; omega

end Static74

public theorem BfsReady74.of_frameOn {n : ℕ} {point : Fin n → ℝ × ℝ}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : BfsReady74 point m) (f : FrameOn W m m')
    (off : ∀ i, bfsPrivate74 n ≤ i → i < bfsPrivate74 n + bp74Static n → ¬ W i) :
    BfsReady74 point m' :=
  h.of_same (f.same off)

public theorem BfsReady74.cellUpdate_ans {n : ℕ} {point : Fin n → ℝ × ℝ}
    {m : Mem (wordWidth 96 n)} (h : BfsReady74 point m) (v : Value (wordWidth 96 n)) :
    BfsReady74 point (BaselineAudit.cellUpdate m dir74Ans v) := by
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fit := static74_fits n
  refine h.of_frameOn (W := fun a ↦ a = dir74Ans)
    ((FrameOn.refl _ m).update (by unfold dir74Ans; omega) rfl) (fun i li _ e ↦ ?_)
  subst e
  unfold bfsPrivate74 dir74Ans at li
  omega

end BaselineAudit

#print axioms BaselineAudit.Dir74.of_same_except_ans
#print axioms BaselineAudit.Dir74Static.of_same_except_ans
#print axioms BaselineAudit.Static74.of_dirs
#print axioms BaselineAudit.Static74.of_same_except_ans
#print axioms BaselineAudit.Static74.of_frameOn
#print axioms BaselineAudit.Static74.cellUpdate_ans
#print axioms BaselineAudit.BfsReady74.of_frameOn
#print axioms BaselineAudit.BfsReady74.cellUpdate_ans
