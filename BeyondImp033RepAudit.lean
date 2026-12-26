module

public import BeyondImp033LayoutAudit

namespace BeyondImp033Rep

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Layout

section Slot

variable {n : ℕ}

@[expose] public def rp33Slot (σ : ℕ) : Fin (2 * σ + 1) := Fin.last (2 * σ)

public theorem rp33Slot_family {σ : ℕ} (hσ : 0 < σ) :
    slotFamily σ (rp33Slot σ) = .cumulative σ := by
  unfold slotFamily rp33Slot
  simp only [Fin.val_last]
  split_ifs with h0 h1
  · omega
  · omega
  · congr 1; omega

public theorem rp33Slot_not_mem (σ : ℕ) : rp33Slot σ ∉ rp31Slots σ := by
  intro h
  unfold rp31Slots at h
  obtain ⟨a, -, e⟩ := List.mem_map.mp h
  have := congrArg Fin.val e
  simp only [Fin.val_castSucc, rp33Slot, Fin.val_last] at this
  omega

public theorem rp33_leg_idx (ctx : Section74Context n) (leg : RoundLeg ctx.σ)
    (hs : leg.source ctx ≠ none) :
    famIdx31 ctx.σ leg.family < 2 * ctx.σ + 1 ∧ famIdx31 ctx.σ leg.family ≠ ctx.σ + 1 := by
  refine ⟨famIdx31_lt leg, ?_⟩
  obtain ⟨p, hp, e⟩ := rp31Slots_cover ctx leg hs
  rw [← e, rp31_famIdx_slot, rp31Slots_getElem]
  rw [rp31Slots_length] at hp
  split_ifs <;> omega

end Slot

section Family

variable {n : ℕ}

public theorem repReady31_of_rep37 {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {m m' : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (h : RepReady31 ctx raw j m)
    (fr : FrameOn (fun a ↦ rep37Writes n a ∨ (148 ≤ a ∧ a < 155)) m m') :
    RepReady31 ctx raw j m' := by
  have sig := st.sigma_eq
  intro leg hs
  obtain ⟨hlt, hne⟩ := rp33_leg_idx ctx leg hs
  have h73 : famIdx31 ctx.σ leg.family < 73 := by omega
  have h37 : famIdx31 ctx.σ leg.family ≠ 37 := by omega
  have F := lay33_facts n
  have low := low_le_seg n
  have eI : repIdBase31 n (famIdx31 ctx.σ leg.family) =
      31 * seg n + famIdx31 ctx.σ leg.family * (2 * n + 1) := rfl
  have eT : repTabBase31 n (famIdx31 ctx.σ leg.family) =
      30 * seg n + famIdx31 ctx.σ leg.family * (n * n) := rfl
  refine repWords31_block_frame h73 (h leg hs) fr (fun a h1 h2 ↦ ?_) (fun a h1 h2 ↦ ?_)
  · rintro (c | c)
    · exact rep37_keeps_other n h73 h37 (Or.inl ⟨h1, h2⟩) c
    · omega
  · rintro (c | c)
    · exact rep37_keeps_other n h73 h37 (Or.inr ⟨h1, h2⟩) c
    · omega

public theorem tableBits_of_rep37 {ctx : Section74Context n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {m m' : Mem (wordWidth 96 n)}
    (bits : View74TableBits ctx raw m)
    (fr : FrameOn (fun a ↦ rep37Writes n a ∨ (148 ≤ a ∧ a < 155)) m m') :
    View74TableBits ctx raw m' := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have segFit := segments_fit n
  have F := lay33_facts n
  have hV : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  have e37 := rep37_in_region n
  refine ⟨bits.1, fun q ↦ ?_⟩
  have := q.isLt
  have := bits.1
  rw [fr.read (by omega) (by unfold rep37Writes rp31W cstackBase; omega)]
  exact bits.2 q

public theorem rp33Family37_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {cg : ℕ}
    (hcg : 309 ≤ cg) (hn : 0 < n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m) (bits : View74TableBits ctx raw m)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (caller : Rp31Caller m (regionBase n .table + familyBitOffset ctx.σ n j (rp33Slot ctx.σ))
      (bitWord _ (familyParams ctx.σ (.cumulative ctx.σ)).1)
      (familyParams ctx.σ (.cumulative ctx.σ)).2.1 (familyParams ctx.σ (.cumulative ctx.σ)).2.2
      (ctx.E - 4 * ctx.Δ + j) (lay33RepId37 n) (lay33RepTab37 n)) :
    MemSpec (rp31Program bfs) m fun k m' ↦
      RepWords31 ctx raw j (.cumulative ctx.σ) (lay33RepId37 n) (lay33RepTab37 n) m' ∧
      Static74 m' ctx L ∧ BfsReady74 ctx.point m' ∧ View74TableBits ctx raw m' ∧
      FrameOn (rep37Writes n) m m' ∧
      (∀ (fi : ℕ) (f : RoundRowFamily), fi < 73 → fi ≠ 37 →
        RepWords31 ctx raw j f (repIdBase31 n fi) (repTabBase31 n fi) m →
        RepWords31 ctx raw j f (repIdBase31 n fi) (repTabBase31 n fi) m') ∧
      (RepReady31 ctx raw j m → RepReady31 ctx raw j m') ∧
      k ≤ repCharge31 T cg n (famZ31 ctx raw j (.cumulative ctx.σ))
        (repQ31 ctx raw j (.cumulative ctx.σ)) := by
  refine MemSpec.mono (rp31Family_spec hbfs hcg hn raw j (rp33Slot ctx.σ)
    (rp33Slot_family ctx.sigmaPos) (fi := 37) (by norm_num) st ready bits hk caller) ?_
  rintro k m' ⟨rw, st', ready', fr, -, cost⟩
  have fr' : FrameOn (fun a ↦ rep37Writes n a ∨ (148 ≤ a ∧ a < 155)) m m' :=
    fr.mono fun a h ↦ Or.inl h
  exact ⟨rw, st', ready', tableBits_of_rep37 bits fr', fr,
    fun fi f h1 h2 hw ↦ repWords_other_of_rep37 h1 h2 hw fr,
    fun h ↦ repReady31_of_rep37 st h fr', cost⟩

end Family

section Block

variable {n : ℕ}

@[expose] public def Rp33Entry (ctx : Section74Context n) (j : Fin ctx.rounds) (E : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  Holds m E (regionBase n .table + familyBitOffset ctx.σ n j (rp33Slot ctx.σ)) ∧
  m (BitVec.ofNat _ (E + 1)) =
    some (.word (bitWord _ (familyParams ctx.σ (.cumulative ctx.σ)).1)) ∧
  Holds m (E + 2) (familyParams ctx.σ (.cumulative ctx.σ)).2.1 ∧
  Holds m (E + 3) (familyParams ctx.σ (.cumulative ctx.σ)).2.2 ∧
  Holds m (E + 4) (lay33RepId37 n) ∧ Holds m (E + 5) (lay33RepTab37 n)

@[expose] public def rp33Block37 (bfs : Stmt) : Stmt :=
  .seq (derefWordCell 168 0 148)
  (.seq (derefWordCell 168 1 149)
  (.seq (derefWordCell 168 2 150)
  (.seq (derefWordCell 168 3 151)
  (.seq (derefWordCell 168 4 153)
  (.seq (derefWordCell 168 5 154) (rp31Program bfs))))))

public theorem rp33Steps_le (T : ℕ → ℕ) {cg : ℕ} (hcg : 351 ≤ cg) (n Z q : ℕ) :
    rp31Steps T n Z q + 42 ≤ repCharge31 T cg n Z q := by
  unfold rp31Steps repCharge31
  have h1 : 351 ≤ cg * (lg31 n + 1) := le_trans hcg (Nat.le_mul_of_pos_right _ (by omega))
  calc Z * (T n + 188 * n + 203) + q * (2 * T n + 190 * n + 190) + 197 * n + 309 + 42
      ≤ 351 * ((Z + q + 1) * (T n + n + 1)) := by nlinarith
    _ ≤ cg * (lg31 n + 1) * ((Z + q + 1) * (T n + n + 1)) := Nat.mul_le_mul_right _ h1

set_option maxHeartbeats 4000000 in

public theorem rp33Block37_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {cg : ℕ}
    (hcg : 351 ≤ cg) (hn : 0 < n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) {E : ℕ} (eLo : 155 ≤ E) (eFit : E + 5 < 2 ^ wordWidth 96 n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m) (bits : View74TableBits ctx raw m)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (ent : Rp33Entry ctx j E m) (c168 : Holds m 168 E)
    (c152 : Holds m 152 (ctx.E - 4 * ctx.Δ + j)) :
    MemSpec (rp33Block37 bfs) m fun k m' ↦
      RepWords31 ctx raw j (.cumulative ctx.σ) (lay33RepId37 n) (lay33RepTab37 n) m' ∧
      Static74 m' ctx L ∧ BfsReady74 ctx.point m' ∧ View74TableBits ctx raw m' ∧
      FrameOn (fun a ↦ rep37Writes n a ∨ (148 ≤ a ∧ a < 155)) m m' ∧
      (∀ (fi : ℕ) (f : RoundRowFamily), fi < 73 → fi ≠ 37 →
        RepWords31 ctx raw j f (repIdBase31 n fi) (repTabBase31 n fi) m →
        RepWords31 ctx raw j f (repIdBase31 n fi) (repTabBase31 n fi) m') ∧
      (RepReady31 ctx raw j m → RepReady31 ctx raw j m') ∧
      k ≤ rp31Steps T n (famZ31 ctx raw j (.cumulative ctx.σ))
        (repQ31 ctx raw j (.cumulative ctx.σ)) + 42 ∧
      k ≤ repCharge31 T cg n (famZ31 ctx raw j (.cumulative ctx.σ))
        (repQ31 ctx raw j (.cumulative ctx.σ)) := by
  have low := low_le_seg n
  have segFit := segments_fit n
  have F := lay33_facts n
  have e37 := rep37_in_region n
  have big : 256 ≤ 2 ^ wordWidth 96 n := by omega
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := ent
  unfold rp33Block37
  mstep derefWordCell_spec (p := E) (off := 0) c168 (by rw [Nat.add_zero]; exact t0)
  mstep derefWordCell_spec (p := E) (off := 1) (by vr_read c168) (by vr_read t1)
  mstep derefWordCell_spec (p := E) (off := 2) (by vr_read c168) (by vr_read t2)
  mstep derefWordCell_spec (p := E) (off := 3) (by vr_read c168) (by vr_read t3)
  mstep derefWordCell_spec (p := E) (off := 4) (by vr_read c168) (by vr_read t4)
  mstep derefWordCell_spec (p := E) (off := 5) (by vr_read c168) (by vr_read t5)
  set m₇ := cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate m 148
    (.word (BitVec.ofNat _ (regionBase n .table + familyBitOffset ctx.σ n j (rp33Slot ctx.σ)))))
    149 (.word (bitWord _ (familyParams ctx.σ (.cumulative ctx.σ)).1)))
    150 (.word (BitVec.ofNat _ (familyParams ctx.σ (.cumulative ctx.σ)).2.1)))
    151 (.word (BitVec.ofNat _ (familyParams ctx.σ (.cumulative ctx.σ)).2.2)))
    153 (.word (BitVec.ofNat _ (lay33RepId37 n))))
    154 (.word (BitVec.ofNat _ (lay33RepTab37 n))) with hm₇
  have f₇ : FrameOn (fun a ↦ (148 ≤ a ∧ a < 152) ∨ a = 153 ∨ a = 154) m m₇ := by vr_frame
  obtain ⟨st₇, ready₇⟩ := rt_keep st ready f₇ fun a h ↦ by omega
  have f₇' : FrameOn (fun a ↦ rep37Writes n a ∨ (148 ≤ a ∧ a < 155)) m m₇ :=
    f₇.mono fun a h ↦ Or.inr (by omega)
  have bits₇ := tableBits_of_rep37 bits f₇'
  have caller : Rp31Caller m₇ (regionBase n .table + familyBitOffset ctx.σ n j (rp33Slot ctx.σ))
      (bitWord _ (familyParams ctx.σ (.cumulative ctx.σ)).1)
      (familyParams ctx.σ (.cumulative ctx.σ)).2.1 (familyParams ctx.σ (.cumulative ctx.σ)).2.2
      (ctx.E - 4 * ctx.Δ + j) (lay33RepId37 n) (lay33RepTab37 n) := by
    refine ⟨by rw [hm₇]; vr_read, by rw [hm₇]; vr_read, by rw [hm₇]; vr_read,
      by rw [hm₇]; vr_read, ?_, by rw [hm₇]; vr_read, by rw [hm₇]; vr_read⟩
    rw [Holds, f₇.read (by omega) (by omega)]
    exact c152
  refine MemSpec.mono (rp31Program_spec hbfs hn raw j (rp33Slot ctx.σ)
    (rp33Slot_family ctx.sigmaPos) st₇ ready₇ bits₇ (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by omega)) hk caller) ?_
  rintro k m' ⟨rw, st', ready', fr, cost⟩
  have frAll : FrameOn (fun a ↦ rep37Writes n a ∨ (148 ≤ a ∧ a < 155)) m m' :=
    f₇'.trans (fr.mono fun a h ↦ Or.inl h)
  refine ⟨rw, st', ready', tableBits_of_rep37 bits frAll, frAll, fun fi f h1 h2 hw ↦ ?_,
    fun h ↦ repReady31_of_rep37 st h frAll, by omega, ?_⟩
  · have eI : repIdBase31 n fi = 31 * seg n + fi * (2 * n + 1) := rfl
    have eT : repTabBase31 n fi = 30 * seg n + fi * (n * n) := rfl
    refine repWords31_block_frame h1 hw frAll (fun a a1 a2 ↦ ?_) (fun a a1 a2 ↦ ?_)
    · rintro (c | c)
      · exact rep37_keeps_other n h1 h2 (Or.inl ⟨a1, a2⟩) c
      · omega
    · rintro (c | c)
      · exact rep37_keeps_other n h1 h2 (Or.inr ⟨a1, a2⟩) c
      · omega
  · exact le_trans (by omega) (rp33Steps_le T hcg n _ _)

end Block

section Ready

variable {n : ℕ}

@[expose] public def RepReady33 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (m : Mem (wordWidth 96 n)) : Prop :=
  RepReady31 ctx raw j m ∧
  RepWords31 ctx raw j (.cumulative ctx.σ) (repIdBase31 n (ctx.σ + 1))
    (repTabBase31 n (ctx.σ + 1)) m

public theorem RepReady33.get {ctx : Section74Context n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {m : Mem (wordWidth 96 n)} (h : RepReady33 ctx raw j m) {f : RoundRowFamily}
    (hf : LegalFamily33 ctx.σ f) :
    RepWords31 ctx raw j f (repIdBase31 n (famIdx33 ctx.σ f)) (repTabBase31 n (famIdx33 ctx.σ f))
      m := by
  by_cases hc : f = .cumulative ctx.σ
  · subst hc
    have e : famIdx33 ctx.σ (.cumulative ctx.σ) = ctx.σ + 1 := by simp [famIdx33]
    rw [e]
    exact h.2
  · have e : famIdx33 ctx.σ f = famIdx31 ctx.σ f := by simp [famIdx33, hc]
    rw [e]
    have pos := ctx.sigmaPos
    have key : ∀ p (hp : p < 2 * ctx.σ), slotFamily ctx.σ ⟨p, by omega⟩ = f →
        f ∈ roundFams31 ctx := by
      intro p hp e
      refine (rp31_mem_roundFams ctx f).mpr ⟨p, by rw [rp31Slots_length]; exact hp, ?_⟩
      rw [← e]
      congr 1
      exact Fin.ext (rp31Slots_getElem _ _ _)
    have mem : f ∈ roundFams31 ctx := by
      cases f with
      | previousFull => exact key 0 (by omega) (by simp [slotFamily])
      | typed t =>
        simp only [LegalFamily33] at hf
        refine key t (by omega) ?_
        simp [slotFamily, show t ≠ 0 by omega, show t ≤ ctx.σ by omega]
      | cumulative t =>
        simp only [LegalFamily33] at hf
        have ht : t ≠ ctx.σ := fun e ↦ hc (by rw [e])
        refine key (ctx.σ + t) (by omega) ?_
        simp only [slotFamily, show ctx.σ + t ≠ 0 by omega, show ¬ ctx.σ + t ≤ ctx.σ by omega,
          ↓reduceIte, Nat.add_sub_cancel_left]
    unfold roundFams31 at mem
    simp only [mem_image, mem_filter, mem_univ, true_and] at mem
    obtain ⟨leg, hs, rfl⟩ := mem
    exact h.1 leg hs

public theorem RepReady33.toRepReady31 {ctx : Section74Context n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {m : Mem (wordWidth 96 n)} (h : RepReady33 ctx raw j m) : RepReady31 ctx raw j m := h.1

end Ready

section Round

variable {n : ℕ}

public theorem rp33Loop_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {cg : ℕ}
    (hcg : 367 ≤ cg) (hn : 0 < n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) (FT : ℕ)
    (ftLo : regionBase n .views + seg n ≤ FT)
    (ftFit : FT + 6 * (2 * ctx.σ) < 2 ^ wordWidth 96 n)
    (ftFree : ∀ a, FT ≤ a → a < FT + 6 * (2 * ctx.σ) → a < segBase n 30 ∨ repIdBase31 n 73 ≤ a)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m) (bits : View74TableBits ctx raw m)
    (tab : Rp31FamTable ctx j (rp31Slots ctx.σ) FT m) (c167 : Holds m 167 (2 * ctx.σ))
    (c168 : Holds m 168 FT) (c152 : Holds m 152 (ctx.E - 4 * ctx.Δ + j)) :
    MemSpec (rp31Loop bfs) m fun k m' ↦
      RepReady31 ctx raw j m' ∧ Static74 m' ctx L ∧ BfsReady74 ctx.point m' ∧
      View74TableBits ctx raw m' ∧ Holds m' 168 (FT + 6 * (2 * ctx.σ)) ∧
      Holds m' 152 (ctx.E - 4 * ctx.Δ + j) ∧ FrameOn (rp31LoopW n) m m' ∧
      k ≤ (∑ f ∈ roundFams31 ctx, repCharge31 T cg n (famZ31 ctx raw j f) (repQ31 ctx raw j f)) +
        3 := by
  have sig := st.sigma_eq
  have hlen := rp31Slots_length ctx.σ
  have segBig := segments_fit n
  have low := low_le_seg n
  set slots := rp31Slots ctx.σ with hslots
  refine MemSpec.mono (MemSpec.countdown (Rp31LoopInv ctx L raw j slots FT m)
    (fun i ↦ rp31LoopCost T ctx raw j slots (slots.length - 1 - i)) (by omega) ?_ ?_
    (N := slots.length) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · intro i m₁ inv
    exact rp31LoopBody_spec hbfs hn raw j (rp31Slots_famIdx_lt (by omega)) (rp31Slots_nodup ctx.σ)
      ftLo (by rw [hlen]; exact ftFit) (by rw [hlen]; exact ftFree) hk inv
  · refine ⟨le_rfl, by rw [hlen]; exact c167, by simpa using c168, c152, st, ready, bits, tab,
      fun p hp h ↦ by omega, FrameOn.refl _ _⟩
  · rintro k m' ⟨⟨-, -, h168, h152, st', ready', bits', -, reps, fr⟩, hk'⟩
    refine ⟨rp31Loop_repReady (fun leg hs ↦ rp31Slots_cover ctx leg hs)
      (fun p hp ↦ reps p hp (by omega)), st', ready', bits', ?_, h152, fr, ?_⟩
    · rw [hlen, Nat.sub_zero] at h168
      exact h168
    · have := Finset.sum_range_reflect (fun p ↦ rp31LoopCost T ctx raw j slots p + 4) slots.length
      rw [this] at hk'
      rw [← rp31_sum_roundFams ctx
        (fun f ↦ repCharge31 T cg n (famZ31 ctx raw j f) (repQ31 ctx raw j f))]
      refine hk'.trans (Nat.add_le_add_right (Finset.sum_le_sum fun p hp ↦ ?_) 3)
      rw [dite_eq_left (mem_range.mp hp)]
      exact rp31LoopCost_le T hcg ctx raw j _ p (mem_range.mp hp)

@[expose] public def rp33Reps (bfs : Stmt) : Stmt := .seq (rp31Loop bfs) (rp33Block37 bfs)

public theorem rp33Round_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {cg : ℕ}
    (hcg : 367 ≤ cg) (hn : 0 < n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) (FT : ℕ)
    (ftLo : regionBase n .views + seg n ≤ FT)
    (ftFit : FT + 6 * (2 * ctx.σ + 1) < 2 ^ wordWidth 96 n)
    (ftFree : ∀ a, FT ≤ a → a < FT + 6 * (2 * ctx.σ + 1) →
      a < segBase n 30 ∨ repIdBase31 n 73 ≤ a)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m) (bits : View74TableBits ctx raw m)
    (tab : Rp31FamTable ctx j (rp31Slots ctx.σ) FT m)
    (ent : Rp33Entry ctx j (FT + 6 * (2 * ctx.σ)) m) (c167 : Holds m 167 (2 * ctx.σ))
    (c168 : Holds m 168 FT) (c152 : Holds m 152 (ctx.E - 4 * ctx.Δ + j)) :
    MemSpec (rp33Reps bfs) m fun k m' ↦
      RepReady33 ctx raw j m' ∧ Static74 m' ctx L ∧ BfsReady74 ctx.point m' ∧
      View74TableBits ctx raw m' ∧ FrameOn (views31Writes n) m m' ∧
      k ≤ (∑ f ∈ roundFams31 ctx, repCharge31 T cg n (famZ31 ctx raw j f) (repQ31 ctx raw j f)) +
        3 + repCharge31 T cg n (famZ31 ctx raw j (.cumulative ctx.σ))
          (repQ31 ctx raw j (.cumulative ctx.σ)) := by
  have sig := st.sigma_eq
  have segBig := segments_fit n
  have low := low_le_seg n
  have F := lay33_facts n
  have hV : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  unfold rp33Reps
  refine MemSpec.bind (rp33Loop_spec hbfs hcg hn raw j FT ftLo (by omega)
    (fun a h1 h2 ↦ ftFree a h1 (by omega)) hk st ready bits tab c167 c168 c152) ?_
  rintro k₁ m₁ ⟨rr₁, st₁, ready₁, bits₁, h168, h152, fr₁, cost₁⟩

  have nw : ∀ r, r ≤ 5 → ¬ rp31LoopW n (FT + 6 * (2 * ctx.σ) + r) := by
    intro r hr
    have := ftFree (FT + 6 * (2 * ctx.σ) + r) (by omega) (by omega)
    unfold rp31LoopW cstackBase
    omega
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := ent
  have ent₁ : Rp33Entry ctx j (FT + 6 * (2 * ctx.σ)) m₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Holds, ← Nat.add_zero (FT + 6 * (2 * ctx.σ)), fr₁.read (by omega) (nw 0 (by omega))]
      simpa using t0
    · rw [fr₁.read (by omega) (nw 1 (by omega))]; exact t1
    · rw [Holds, fr₁.read (by omega) (nw 2 (by omega))]; exact t2
    · rw [Holds, fr₁.read (by omega) (nw 3 (by omega))]; exact t3
    · rw [Holds, fr₁.read (by omega) (nw 4 (by omega))]; exact t4
    · rw [Holds, fr₁.read (by omega) (nw 5 (by omega))]; exact t5
  refine MemSpec.mono (rp33Block37_spec hbfs (cg := cg) (by omega) hn raw j (by omega)
    (by omega) st₁ ready₁ bits₁ hk ent₁ h168 h152) ?_
  rintro k₂ m₂ ⟨rw₂, st₂, ready₂, bits₂, fr₂, -, keep₂, -, cost₂⟩
  have e37 : ctx.σ + 1 = 37 := by omega
  refine ⟨⟨keep₂ rr₁, ?_⟩, st₂, ready₂, bits₂, ?_, by omega⟩
  · rw [e37]
    exact rw₂
  · refine (fr₁.mono fun a h ↦ rp31LoopW_views n a h).trans (fr₂.mono fun a h ↦ ?_)
    rcases h with h | h
    · exact rp31W_views (fi := 37) (by norm_num) a h
    · unfold views31Writes; omega

public theorem rp33Round_tail {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {cg : ℕ}
    (hcg : 367 ≤ cg) (hn : 0 < n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m) (bits : View74TableBits ctx raw m)
    (tab : Rp31FamTable ctx j (rp31Slots ctx.σ) (repIdBase31 n 73) m)
    (ent : Rp33Entry ctx j (repIdBase31 n 73 + 6 * (2 * ctx.σ)) m)
    (c167 : Holds m 167 (2 * ctx.σ)) (c168 : Holds m 168 (repIdBase31 n 73))
    (c152 : Holds m 152 (ctx.E - 4 * ctx.Δ + j)) :
    MemSpec (rp33Reps bfs) m fun k m' ↦
      RepReady33 ctx raw j m' ∧ Static74 m' ctx L ∧ BfsReady74 ctx.point m' ∧
      View74TableBits ctx raw m' ∧ FrameOn (views31Writes n) m m' ∧
      k ≤ (∑ f ∈ roundFams31 ctx, repCharge31 T cg n (famZ31 ctx raw j f) (repQ31 ctx raw j f)) +
        3 + repCharge31 T cg n (famZ31 ctx raw j (.cumulative ctx.σ))
          (repQ31 ctx raw j (.cumulative ctx.σ)) := by
  have sig := st.sigma_eq
  obtain ⟨lo, fit⟩ := rp31_famTable_tail n
  exact rp33Round_spec hbfs hcg hn raw j _ lo (by omega) (fun a h1 _ ↦ Or.inr h1) hk st ready
    bits tab ent c167 c168 c152

end Round

end BeyondImp033Rep

#print axioms BeyondImp033Rep.rp33Slot_family
#print axioms BeyondImp033Rep.rp33Slot_not_mem
#print axioms BeyondImp033Rep.rp33_leg_idx
#print axioms BeyondImp033Rep.repReady31_of_rep37
#print axioms BeyondImp033Rep.tableBits_of_rep37
#print axioms BeyondImp033Rep.rp33Family37_spec
#print axioms BeyondImp033Rep.rp33Steps_le
#print axioms BeyondImp033Rep.rp33Block37_spec
#print axioms BeyondImp033Rep.RepReady33.get
#print axioms BeyondImp033Rep.RepReady33.toRepReady31
#print axioms BeyondImp033Rep.rp33Loop_spec
#print axioms BeyondImp033Rep.rp33Round_spec
#print axioms BeyondImp033Rep.rp33Round_tail
