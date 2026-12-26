module

public import BeyondImp035ReadoutAudit
public import Global74RoundDriverAudit

namespace BeyondImp035DriverRd

open scoped BigOperators
open BaselineAudit UDG.Ram BeyondImp035Partition BeyondImp035RoundSpec BeyondImp035Readout

section piece
variable {n : ℕ}

private theorem pc_E_lt {w : ℕ} {m : Mem w} {ctx : Section74Context n} {L : StaticData74 n}
    (h : Static74 m ctx L) (npos : 0 < n) : ctx.E < n := by
  rw [h.E_eq]
  have conn : ctx.graph.Connected := h.valid.connected
  have bot : (⊥ : ℕ) < n := by rw [Nat.bot_eq_zero]; exact npos
  unfold StaticData74.E
  refine (Finset.sup_lt_iff bot).mpr fun v _ ↦ ?_
  unfold StaticData74.ecc
  exact (Finset.sup_lt_iff bot).mpr fun t _ ↦ piece74_dist_lt conn v t

public theorem pc_rFits35 {w : ℕ} {m : Mem w} {ctx : Section74Context n} {L : StaticData74 n}
    (st : Static74 m ctx L) (npos : 0 < n) {p : Fin L.count} (hp : p ∈ selected35 ctx L)
    (j : Fin ctx.rounds) :
    ctx.E - 4 * ctx.Δ + j + 2 < 2 ^ wordWidth 96 n ∧ (j : ℕ) < 2 ^ wordWidth 96 n := by
  have hE := pc_E_lt st npos
  have hΔ := selected35_delta_le_n st.valid.bd_inj hp
  have hj := j.isLt
  have hr : ctx.rounds = 5 * ctx.Δ + 1 := rfl
  have quad := quadratic_le_seg n
  have fit := segments_fit n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at quad
  have hX : ctx.E - 4 * ctx.Δ ≤ ctx.E := Nat.sub_le _ _
  constructor <;> omega

public theorem rd_start_facts35 {ctx : Section74Context n} {L : StaticData74 n} {w : ℕ}
    {m : Mem w} (st : Static74 m ctx L) {p : Fin L.count} (hp : p ∈ selected35 ctx L)
    (j : ℕ) (hj : j = 0) (order : Fin n ≃ Fin n) :
    ∀ v ∈ L.piece p, CanonicalRuns (startRow74 order (pieceGround74 ctx L p) ctx.E ctx.Δ v) ∧
      (∀ x ∈ startRow74 order (pieceGround74 ctx L p) ctx.E ctx.Δ v,
        x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns order (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v)
        (startRow74 order (pieceGround74 ctx L p) ctx.E ctx.Δ v) := by
  intro v hv
  obtain ⟨c1, -, c3⟩ := startRow74_shape order (pieceGround74 ctx L p) ctx.E ctx.Δ v
  refine ⟨c1, c3, ?_⟩
  have h := startRow74_previousFull st p (mem_selected35_iff.mp hp).2 order hv
  subst hj
  unfold clipRow74
  rw [pieceGround74, relevantFinset_coe]
  exact h

end piece

section loop
variable {n : ℕ}

@[expose] public noncomputable def donePieces35 (ctx : Section74Context n) (L : StaticData74 n)
    (k : ℕ) : Finset (Fin L.count) :=
  (selected35 ctx L).filter fun q ↦ (q : ℕ) < k

variable {ctx : Section74Context n} {L : StaticData74 n}

public theorem rd_mem_done35 {k : ℕ} {q : Fin L.count} :
    q ∈ donePieces35 ctx L k ↔ q ∈ selected35 ctx L ∧ (q : ℕ) < k := by
  unfold donePieces35
  simp only [Finset.mem_filter]

public theorem rd_done_succ_large35 {p : Fin L.count} (hp : p ∈ selected35 ctx L) :
    donePieces35 ctx L (p + 1) = insert p (donePieces35 ctx L p) := by
  ext q
  simp only [rd_mem_done35, Finset.mem_insert]
  constructor
  · rintro ⟨hq, hlt⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact Or.inr ⟨hq, h⟩
    · exact Or.inl (Fin.ext h)
  · rintro (rfl | ⟨hq, h⟩)
    · exact ⟨hp, Nat.lt_succ_self _⟩
    · exact ⟨hq, by omega⟩

public theorem rd_done_succ_small35 {p : Fin L.count} (hp : p ∉ selected35 ctx L) :
    donePieces35 ctx L (p + 1) = donePieces35 ctx L p := by
  ext q
  simp only [rd_mem_done35]
  constructor
  · rintro ⟨hq, hlt⟩
    refine ⟨hq, ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact h
    · exact absurd (Fin.ext h ▸ hq) hp
  · rintro ⟨hq, h⟩
    exact ⟨hq, by omega⟩

public theorem rd_not_mem_done_self35 (p : Fin L.count) : p ∉ donePieces35 ctx L p :=
  fun h ↦ lt_irrefl _ (rd_mem_done35.mp h).2

public theorem rd_done_count35 : donePieces35 ctx L L.count = selected35 ctx L := by
  ext q
  simp only [rd_mem_done35, and_iff_left_iff_imp]
  exact fun _ ↦ q.isLt

public theorem rd_done_zero35 : donePieces35 ctx L 0 = ∅ := by
  ext q
  simp [rd_mem_done35]

public theorem rd_bankRows_frame35 {m m' : Mem (wordWidth 96 n)} {bank : Region74}
    {ord : Fin n ≃ Fin n} {rows : Fin L.count → Fin n → Set (Fin n)} {W : ℕ → Prop}
    (h : BankRows35 ctx L m bank ord rows) (F : FrameOn W m m')
    (hW : ∀ a, regionBase n bank ≤ a → a < regionBase n bank + seg n → ¬ W a)
    (fits : regionBase n bank + seg n ≤ 2 ^ wordWidth 96 n) (cN : L.count ≤ n) :
    BankRows35 ctx L m' bank ord rows := by
  intro p hp
  obtain ⟨o, row, h1, h2, h3, h4, h5⟩ := h p hp
  have := p.isLt
  have q := low_le_seg n
  have h2' := h2
  unfold bankTable74 at h2'
  exact ⟨o, row, rd_hold F h1 (by omega) (hW _ (by omega) (by omega)), h2, h3,
    h4.of_same (F.same fun a l u ↦ hW a (by omega) (by omega)), h5⟩

public theorem rd_readout_lt35 {w : ℕ} {m : Mem w} (st : Static74 m ctx L) (npos : 0 < n)
    (j : Fin ctx.rounds) {q : Fin L.count} (hq : q ∈ selected35 ctx L) :
    pieceReadout74 ctx L j q < 2 ^ wordWidth 96 n := by
  have hr := (pc_rFits35 st npos hq j).1
  have rad : (ctx.radius j).toNat + 1 = ctx.E - 4 * ctx.Δ + j + 2 := by
    rw [← bdInsert_radius]
    simp only [Int.toNat_natCast]
  unfold pieceReadout74
  split_ifs <;> omega

public theorem rd_ans_lt35 {w : ℕ} {m : Mem w} (st : Static74 m ctx L) (npos : 0 < n)
    (j : Fin ctx.rounds) {ans : ℕ} (hans : ans < 2 ^ wordWidth 96 n) (S : Finset (Fin L.count))
    (hS : S ⊆ selected35 ctx L) :
    max ans (S.sup (pieceReadout74 ctx L j)) < 2 ^ wordWidth 96 n := by
  have : S.sup (pieceReadout74 ctx L j) < 2 ^ wordWidth 96 n :=
    (Finset.sup_lt_iff (by simp)).mpr fun q hq ↦ rd_readout_lt35 st npos j (hS hq)
  omega

end loop

section assemble
variable {n : ℕ}

public theorem rd_clip_handoff35 {ctx : Section74Context n} {L : StaticData74 n} {w : ℕ}
    {m : Mem w} (st : Static74 m ctx L) {p : Fin L.count} (hp : p ∈ selected35 ctx L)
    (j : ℕ) {v : Fin n} (hv : v ∈ L.piece p) :
    clipRow74 ctx L (j + 1) p .previousFull v = clipRow74 ctx L j p (.cumulative ctx.σ) v := by
  rw [clipRow74_cumulative_eq_pieceRows35 st hp j hv,
    ((st.piece_rows p (mem_selected35_iff.mp hp).2 (j + 1)) v (Finset.mem_coe.mpr hv)).1]
  unfold clipRow74
  rw [pieceGround74, relevantFinset_coe]

end assemble

end BeyondImp035DriverRd

#print axioms BeyondImp035DriverRd.pc_rFits35
#print axioms BeyondImp035DriverRd.rd_start_facts35
#print axioms BeyondImp035DriverRd.rd_mem_done35
#print axioms BeyondImp035DriverRd.rd_done_succ_large35
#print axioms BeyondImp035DriverRd.rd_done_succ_small35
#print axioms BeyondImp035DriverRd.rd_not_mem_done_self35
#print axioms BeyondImp035DriverRd.rd_done_count35
#print axioms BeyondImp035DriverRd.rd_done_zero35
#print axioms BeyondImp035DriverRd.rd_bankRows_frame35
#print axioms BeyondImp035DriverRd.rd_readout_lt35
#print axioms BeyondImp035DriverRd.rd_ans_lt35
#print axioms BeyondImp035DriverRd.rd_clip_handoff35
