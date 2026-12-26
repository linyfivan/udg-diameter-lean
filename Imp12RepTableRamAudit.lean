module

public import View74RowsAudit
public import Bfs74SeedsAudit
public import Section74ShatterAudit

namespace ImproveAudit

open BaselineAudit UDG.Ram

open scoped ENat

private theorem rt_seedDist_lt_iff_exists_edist {n : ℕ} {G : SimpleGraph (Fin n)}
    {seeds : Set (Fin n)} {k : ℕ} {v : Fin n} :
    seedDist G seeds k v < n ↔ ∃ x ∈ seeds, G.edist x v ≤ (k : ℕ∞) := by
  rw [seedDist_lt_iff]
  constructor
  · rintro ⟨i, hi, ⟨x, hx, d⟩, -⟩
    exact ⟨x, hx, d.trans (by exact_mod_cast hi)⟩
  · intro reach
    have le : (⨅ s ∈ seeds, G.edist s v) ≤ (k : ℕ∞) := reachedBySeeds_iff_iInf_le.mp reach
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top k) le)
    refine ⟨m, ?_, seedLayer_iff_iInf_eq.mpr hm.symm⟩
    rw [← hm] at le
    exact_mod_cast le

private theorem rt_seedDist_singleton_lt_iff {n : ℕ} {G : SimpleGraph (Fin n)} {a v : Fin n}
    {k : ℕ} : seedDist G {a} k v < n ↔ G.edist a v ≤ (k : ℕ∞) := by
  rw [rt_seedDist_lt_iff_exists_edist]
  simp

private theorem rt_typed_iff {n : ℕ} {G : SimpleGraph (Fin n)} {types : Set (Fin n)} {r : ℤ}
    (pos : 0 < r) {s a : Fin n} :
    a ∈ signedTypedBall G types r s ↔
      seedDist G {v | seedDist G {a} (r - 1).toNat v < n ∧ v ∈ types} 1 s < n := by
  change (0 < r ∧ HasTypedFirstTick G types s a (r - 1).toNat) ↔ _
  rw [hasTypedFirstTick_iff_seed_distance, rt_seedDist_lt_iff_exists_edist]
  simp only [Set.mem_ofPred_eq, rt_seedDist_singleton_lt_iff, Nat.cast_one,
    SimpleGraph.edist_le_one_iff_adj_or_eq]
  constructor
  · rintro ⟨-, v, hv, near, d⟩
    refine ⟨v, ⟨by rw [G.edist_comm]; exact d, hv⟩, ?_⟩
    rcases near with rfl | adj
    · exact Or.inr rfl
    · exact Or.inl adj.symm
  · rintro ⟨v, ⟨d, hv⟩, near⟩
    refine ⟨pos, v, hv, ?_, by rw [G.edist_comm]; exact d⟩
    rcases near with adj | rfl
    · exact Or.inr adj.symm
    · exact Or.inl rfl

@[expose] public def repParams : RoundRowFamily → Bool × ℕ × ℕ
  | .previousFull => (false, 0, 0)
  | .typed t => (true, t - 1, t)
  | .cumulative t => (true, 0, t)

@[expose] public noncomputable def repColumnBit {n : ℕ} (G : SimpleGraph (Fin n))
    (kind : Fin n → ℕ) (nbr : Bool) (lo hi k : ℕ) (a s : Fin n) : Bool :=
  if nbr then
    decide (seedDist G {v | seedDist G {a} k v < n ∧ lo ≤ kind v ∧ kind v < hi} 1 s < n)
  else decide (seedDist G {a} k s < n)

public theorem repColumnBit_eq {n : ℕ} (G : SimpleGraph (Fin n)) (kind : Fin n → ℕ) {r : ℤ}
    (hr : 1 ≤ r) (f : RoundRowFamily) (a s : Fin n) :
    repColumnBit G kind (repParams f).1 (repParams f).2.1 (repParams f).2.2 (r - 1).toNat a s =
      roundBallBit G kind r f s a := by
  classical
  unfold repColumnBit roundBallBit
  cases f with
  | previousFull =>
    simp only [repParams, Bool.false_eq_true, ↓reduceIte]
    apply decide_eq_decide.mpr
    change _ ↔ a ∈ signedBall G (r - 1) s
    rw [rt_seedDist_singleton_lt_iff]
    change _ ↔ 0 ≤ r - 1 ∧ G.edist s a ≤ ((r - 1).toNat : ℕ∞)
    rw [G.edist_comm]
    exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
  | typed t =>
    simp only [repParams, ↓reduceIte]
    apply decide_eq_decide.mpr
    change _ ↔ a ∈ signedTypedBall G {v | kind v + 1 = t} r s
    rw [rt_typed_iff (by omega)]
    have e : {v | seedDist G {a} (r - 1).toNat v < n ∧ t - 1 ≤ kind v ∧ kind v < t} =
        {v | seedDist G {a} (r - 1).toNat v < n ∧ v ∈ {v | kind v + 1 = t}} := by
      ext v
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨d, h1, h2⟩
        exact ⟨d, by omega⟩
      · rintro ⟨d, h⟩
        exact ⟨d, by omega, by omega⟩
    rw [e]
  | cumulative t =>
    simp only [repParams, ↓reduceIte]
    apply decide_eq_decide.mpr
    change _ ↔ a ∈ signedTypedBall G {v | kind v < t} r s
    rw [rt_typed_iff (by omega)]
    have e : {v | seedDist G {a} (r - 1).toNat v < n ∧ 0 ≤ kind v ∧ kind v < t} =
        {v | seedDist G {a} (r - 1).toNat v < n ∧ v ∈ {v | kind v < t}} := by
      ext v
      simp only [Set.mem_ofPred_eq, Nat.zero_le, true_and]
    rw [e]

@[expose] public def rtMark1Body (C : ℕ) : Stmt :=
  .seq (wordOpCell .eq (C + 16) (C + 15) (C + 14))
  (.seq (storeWordDeref (C + 16) (C + 15) 0)
  (.seq (addConstCell (C + 15) (C + 15) 1) (subConstCell (C + 12) (C + 12) 1)))

@[expose] public def rtMark1Loop (C : ℕ) : Stmt := whileCell (C + 12) (rtMark1Body C)

public theorem rtMark1Loop_spec {w n C Sd a : ℕ} {m : Mem w}
    (ctrl : C + 19 ≤ Sd) (fit : Sd + n < 2 ^ w) (ha : a < n)
    (cntCell : Holds m (C + 12) n) (spCell : Holds m (C + 15) Sd)
    (tgCell : Holds m (C + 14) (Sd + a)) :
    MemSpec (rtMark1Loop C) m fun k m' ↦
      (∀ v : Fin n, Holds m' (Sd + v) (if (v : ℕ) = a then 1 else 0)) ∧
      FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨ (Sd ≤ i ∧ i < Sd + n)) m m' ∧
      k ≤ 30 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 26)
    (fun i m' ↦ i ≤ n ∧ Holds m' (C + 12) i ∧ Holds m' (C + 15) (Sd + (n - i)) ∧
      Holds m' (C + 14) (Sd + a) ∧
      (∀ v : Fin n, (v : ℕ) < n - i → Holds m' (Sd + v) (if (v : ℕ) = a then 1 else 0)) ∧
      FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨ (Sd ≤ i ∧ i < Sd + n)) m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hle, hc', -⟩
    exact ⟨by omega, hc'⟩
  · rintro i m₁ ⟨hle, hcnt, hsp, tg, done, f⟩
    have hv : n - (i + 1) < n := by omega
    let v : Fin n := ⟨n - (i + 1), hv⟩
    unfold rtMark1Body
    mstep wordOpCell_spec (op := .eq) hsp tg
      (evalWordBinary_eq_ofNat (w := w) (a := Sd + (n - (i + 1))) (b := Sd + a)
        (by omega) (by omega))
    mstep storeWordDeref_spec (p := Sd + (n - (i + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_read tg, ?_, ?_⟩, by omega⟩
    · intro u hu
      by_cases huv : (u : ℕ) = n - (i + 1)
      · obtain rfl : u = v := Fin.ext huv
        have e : decide (Sd + (n - (i + 1)) = Sd + a) = decide (n - (i + 1) = a) := by
          simp only [decide_eq_decide]
          omega
        simp (disch := omega) only [Holds, v, cellUpdate_other, cellUpdate_same, Nat.add_zero]
        rw [e, bitWord_eq_ofNat_ite]
        by_cases h : n - (i + 1) = a <;> simp [h]
      · have old := done u (by omega)
        vr_read old
    · vr_frame
  · refine ⟨le_rfl, cntCell, by simpa using spCell, tgCell, fun v hv ↦ by omega, FrameOn.refl _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, done, f⟩, hk⟩
    exact ⟨fun v ↦ done v (by omega), f, by omega⟩

@[expose] public def rtMark2Body (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 13) 0 (C + 16))
  (.seq (wordOpCell .lt (C + 16) (C + 16) dir74N)
  (.seq (derefWordCell (C + 14) 0 (C + 17))
  (.seq (wordOpCell .le (C + 18) (C + 4) (C + 17))
  (.seq (wordOpCell .and (C + 16) (C + 16) (C + 18))
  (.seq (wordOpCell .lt (C + 18) (C + 17) (C + 5))
  (.seq (wordOpCell .and (C + 16) (C + 16) (C + 18))
  (.seq (storeWordDeref (C + 16) (C + 15) 0)
  (.seq (addConstCell (C + 13) (C + 13) 1)
  (.seq (addConstCell (C + 14) (C + 14) 1)
  (.seq (addConstCell (C + 15) (C + 15) 1) (subConstCell (C + 12) (C + 12) 1)))))))))))

@[expose] public def rtMark2Loop (C : ℕ) : Stmt := whileCell (C + 12) (rtMark2Body C)

@[expose] public def rtMark2Bit (n lo hi d κ : ℕ) : Bool :=
  (decide (d < n) && decide (lo ≤ κ)) && decide (κ < hi)

public theorem rtMark2Loop_spec {w n C K0 Sd Dd lo hi : ℕ} {m : Mem w} {d kind : Fin n → ℕ}
    (ctrl : C + 19 ≤ dir74N) (nK : dir74N < K0) (kS : K0 + n ≤ Sd) (sD : Sd + n ≤ Dd)
    (fit : Dd + n < 2 ^ w) (loFit : lo < 2 ^ w) (hiFit : hi < 2 ^ w)
    (dFit : ∀ v, d v < 2 ^ w) (kindFit : ∀ v, kind v < 2 ^ w)
    (nCell : Holds m dir74N n)
    (dCells : ∀ v : Fin n, Holds m (Dd + v) (d v))
    (kCells : ∀ v : Fin n, Holds m (K0 + v) (kind v))
    (loCell : Holds m (C + 4) lo) (hiCell : Holds m (C + 5) hi)
    (cntCell : Holds m (C + 12) n) (dpCell : Holds m (C + 13) Dd)
    (kpCell : Holds m (C + 14) K0) (spCell : Holds m (C + 15) Sd) :
    MemSpec (rtMark2Loop C) m fun k m' ↦
      (∀ v : Fin n, Holds m' (Sd + v) (if rtMark2Bit n lo hi (d v) (kind v) then 1 else 0)) ∧
      FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨ (Sd ≤ i ∧ i < Sd + n)) m m' ∧
      k ≤ 84 * n + 3 := by
  have nFit : n < 2 ^ w := by omega
  refine MemSpec.mono (MemSpec.countdown_const (c := 80)
    (fun i m' ↦ i ≤ n ∧ Holds m' (C + 12) i ∧ Holds m' (C + 13) (Dd + (n - i)) ∧
      Holds m' (C + 14) (K0 + (n - i)) ∧ Holds m' (C + 15) (Sd + (n - i)) ∧
      (∀ v : Fin n, (v : ℕ) < n - i →
        Holds m' (Sd + v) (if rtMark2Bit n lo hi (d v) (kind v) then 1 else 0)) ∧
      FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨ (Sd ≤ i ∧ i < Sd + n)) m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hle, hc', -⟩
    exact ⟨by omega, hc'⟩
  · rintro i m₁ ⟨hle, hcnt, hdp, hkp, hsp, done, f⟩
    have hv : n - (i + 1) < n := by omega
    let v : Fin n := ⟨n - (i + 1), hv⟩
    have rd : Holds m₁ (Dd + (n - (i + 1))) (d v) := by
      unfold Holds
      rw [f.read (i := Dd + (n - (i + 1))) (by omega) (by omega)]
      exact dCells v
    have rk : Holds m₁ (K0 + (n - (i + 1))) (kind v) := by
      unfold Holds
      rw [f.read (i := K0 + (n - (i + 1))) (by omega) (by omega)]
      exact kCells v
    have rn : Holds m₁ dir74N n := by
      unfold Holds
      rw [f.read (i := dir74N) (by omega) (by omega)]
      exact nCell
    have r4 : Holds m₁ (C + 4) lo := by
      unfold Holds
      rw [f.read (i := C + 4) (by omega) (by omega)]
      exact loCell
    have r5 : Holds m₁ (C + 5) hi := by
      unfold Holds
      rw [f.read (i := C + 5) (by omega) (by omega)]
      exact hiCell
    unfold rtMark2Body
    mstep derefWordCell_spec (p := Dd + (n - (i + 1))) hdp (by cell_read)
    mstep wordOpCell_spec (op := .lt) (by cell_read) (by cell_read)
      (evalWordBinary_lt_ofNat (w := w) (a := d v) (b := n) (dFit v) nFit)
    mstep derefWordCell_spec (p := K0 + (n - (i + 1))) (by cell_read) (by cell_read)
    mstep wordOpCell_spec (op := .le) (by cell_read) (by cell_read)
      (evalWordBinary_le_ofNat (w := w) (a := lo) (b := kind v) loFit (kindFit v))
    mstep wordOpCell_spec (op := .and) (by cell_read) (by cell_read)
      (evalWordBinary_and_bitWord w _ _)
    mstep wordOpCell_spec (op := .lt) (by cell_read) (by cell_read)
      (evalWordBinary_lt_ofNat (w := w) (a := kind v) (b := hi) (kindFit v) hiFit)
    mstep wordOpCell_spec (op := .and) (by cell_read) (by cell_read)
      (evalWordBinary_and_bitWord w _ _)
    mstep storeWordDeref_spec (p := Sd + (n - (i + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, by vr_val, ?_, ?_⟩, by omega⟩
    · intro u hu
      by_cases huv : (u : ℕ) = n - (i + 1)
      · obtain rfl : u = v := Fin.ext huv
        simp (disch := omega) only [Holds, v, cellUpdate_other, cellUpdate_same, Nat.add_zero]
        rw [bitWord_eq_ofNat_ite]
        rfl
      · have old := done u (by omega)
        vr_read old
    · vr_frame
  · refine ⟨le_rfl, cntCell, by simpa using dpCell, by simpa using kpCell, by simpa using spCell,
      fun v hv ↦ by omega, FrameOn.refl _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, -, done, f⟩, hk⟩
    exact ⟨fun v ↦ done v (by omega), f, by omega⟩

public theorem rt_keep {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {W : ℕ → Prop}
    {m m' : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m)
    (f : FrameOn W m m')
    (hW : ∀ i, W i → i < 192 ∨ (regionBase n .bfsWork ≤ i ∧ i < bfsDist74 n) ∨
      regionBase n .bfsWork + seg n ≤ i) :
    Static74 m' ctx L ∧ BfsReady74 ctx.point m' := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  have pf := bfs74_private_fits n
  have sc := bp74Static_le_cells n
  refine ⟨st.of_same (by omega) (f.same fun i h1 h2 hw ↦ ?_) (f.same fun i h1 h2 hw ↦ ?_)
    (f.same fun i h1 h2 hw ↦ ?_), ready.of_same (f.same fun i h1 h2 hw ↦ ?_)⟩
  · have := hW i hw
    simp only [low74Dir, cstackBase] at h1 h2
    omega
  · have := hW i hw
    omega
  · have := hW i hw
    omega
  · have := hW i hw
    omega

private theorem rt_mask1 {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n) :
    maskedGraph G (fun v : Fin n ↦ if (v : ℕ) = a then 1 else 0) = G ∧
      maskSeeds (fun v : Fin n ↦ if (v : ℕ) = a then 1 else 0) = {a} := by
  refine ⟨maskedGraph_eq_of_ne_two _ fun v ↦ by split <;> omega, ?_⟩
  ext v
  simp only [maskSeeds, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  by_cases h : (v : ℕ) = a
  · simp [Fin.ext h]
  · simp only [h, ↓reduceIte, zero_ne_one, false_iff]
    exact fun e ↦ h (congrArg Fin.val e)

private theorem rt_maskBool {n : ℕ} (G : SimpleGraph (Fin n)) (b : Fin n → Bool) :
    maskedGraph G (fun v ↦ if b v then 1 else 0) = G ∧
      maskSeeds (fun v ↦ if b v then 1 else 0) = {v | b v = true} := by
  refine ⟨maskedGraph_eq_of_ne_two _ fun v ↦ by split <;> omega, ?_⟩
  ext v
  simp only [maskSeeds, Set.mem_ofPred_eq]
  cases b v <;> simp

@[expose] public def rtBitPart (C : ℕ) : Stmt :=
  .seq (copyWordCell dir74N (C + 12))
  (.seq (addConstCell (C + 15) (dir74Base .bfsWork) 17)
  (.seq (bumpCell (C + 15) (C + 15) dir74N 1) (bitLoop C)))

public theorem rtBitPart_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {C P : ℕ} {dd : Fin n → ℕ}
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (outLo : regionBase n .bfsWork + seg n ≤ P) (outFit : P + n < 2 ^ wordWidth 96 n)
    (dLe : ∀ v, dd v ≤ n) (dCells : ∀ v : Fin n, Holds m (bfsDist74 n + v) (dd v))
    (wpCell : Holds m (C + 1) P) :
    MemSpec (rtBitPart C) m fun c m' ↦
      (∀ s : Fin n, Holds m' (P + s) (decide (dd s < n)).toNat) ∧
      Holds m' (C + 1) (P + n) ∧ BfsReady74 ctx.point m' ∧ Static74 m' ctx L ∧
      FrameOn (fun i ↦ i = C + 1 ∨ (C + 12 ≤ i ∧ i < C + 19) ∨ (P ≤ i ∧ i < P + n)) m m' ∧
      c ≤ 43 * n + 21 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  have dW := dB .bfsWork
  have hdW : dir74Base .bfsWork = 228 := rfl
  have hN : dir74N = 193 := rfl
  unfold rtBitPart
  mstep copyWordCell_spec (by vr_read dN)
  mstep addConstCell_spec (by vr_read dW)
  mstep bumpCell_spec (by vr_read) (by vr_read dN)
  have dCells' : ∀ v : Fin n, (cellUpdate (cellUpdate (cellUpdate m (C + 12)
      (.word (BitVec.ofNat _ n))) (C + 15)
      (.word (BitVec.ofNat _ (regionBase n .bfsWork + 17))))
      (C + 15) (.word (BitVec.ofNat _ (regionBase n .bfsWork + 17 + 1 * n))))
      (BitVec.ofNat _ (regionBase n .bfsWork + 17 + 1 * n + v)) =
      some (.word (BitVec.ofNat _ (dd v))) := by
    intro v
    simp (disch := omega) only [cellUpdate_other]
    rw [show regionBase n .bfsWork + 17 + 1 * n + v = bfsDist74 n + v by
      unfold bfsDist74; omega]
    exact dCells v
  refine MemSpec.mono (bitLoop_spec (Dd := regionBase n .bfsWork + 17 + 1 * n) (P := P)
    (by omega) (by omega) (by omega) outFit (fun v ↦ by have := dLe v; omega)
    (by vr_read dN) dCells' (by vr_read wpCell) (by vr_read) (by vr_read)) ?_
  rintro k₄ m₄ ⟨rowWords, wp, f₄, c₄⟩
  have fA : FrameOn (fun i ↦ i = C + 1 ∨ (C + 12 ≤ i ∧ i < C + 19) ∨ (P ≤ i ∧ i < P + n)) m
      m₄ := by
    refine FrameOn.trans ?_ (f₄.mono fun i h ↦ by omega)
    vr_frame
  obtain ⟨st₄, ready₄⟩ := rt_keep st ready fA fun i h ↦ by omega
  refine ⟨fun s ↦ ?_, wp, ready₄, st₄, fA, by omega⟩
  have := rowWords s (by simp)
  simp only [List.getElem_map, List.getElem_finRange] at this
  exact this

@[expose] public def rtSource (bfs : Stmt) (C : ℕ) : Stmt :=
  .seq (copyWordCell dir74N (C + 12))
  (.seq (addConstCell (C + 15) (dir74Base .bfsWork) 16)
  (.seq (bumpCell (C + 14) (C + 15) C 1)
  (.seq (rtMark1Loop C)
  (.seq (storeWordDeref (C + 2) (dir74Base .bfsWork) 0) bfs))))

public theorem rtSource_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    {C k : ℕ} (a : Fin n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192) (hk : k < 2 ^ wordWidth 96 n)
    (aCell : Holds m C a) (kCell : Holds m (C + 2) k) :
    MemSpec (rtSource bfs C) m fun c m' ↦
      (∀ v : Fin n, Holds m' (bfsDist74 n + v) (seedDist ctx.graph {a} k v)) ∧
      BfsReady74 ctx.point m' ∧ Static74 m' ctx L ∧
      FrameOn (fun i ↦ i < 128 ∨ (C + 12 ≤ i ∧ i < C + 19) ∨ (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n)) m m' ∧
      c ≤ T n + 30 * n + 28 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  have dW := dB .bfsWork
  have hdW : dir74Base .bfsWork = 228 := rfl
  have hN : dir74N = 193 := rfl
  have ha := a.isLt
  unfold rtSource
  mstep copyWordCell_spec (by vr_read dN)
  mstep addConstCell_spec (by vr_read dW)
  mstep bumpCell_spec (by vr_read) (by vr_read aCell)
  refine MemSpec.bind (rtMark1Loop_spec (Sd := regionBase n .bfsWork + 16) (a := a)
    (by omega) (by omega) ha (by vr_read) (by vr_read) (by vr_val)) ?_
  rintro k₄ m₄ ⟨marks, f₄, c₄⟩
  have fA : FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨
      (regionBase n .bfsWork + 16 ≤ i ∧ i < regionBase n .bfsWork + 16 + n)) m m₄ := by
    refine FrameOn.trans ?_ (f₄.mono fun i h ↦ by omega)
    vr_frame
  have k4 : Holds m₄ (C + 2) k := by
    unfold Holds
    rw [fA.read (i := C + 2) (by omega) (by omega)]
    exact kCell
  have w4 : Holds m₄ (dir74Base .bfsWork) (regionBase n .bfsWork) := by
    unfold Holds
    rw [fA.read (i := dir74Base .bfsWork) (by omega) (by omega)]
    exact dW
  mstep storeWordDeref_spec (p := regionBase n .bfsWork) k4 w4

  have fB : FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨
      (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + 16 + n)) m
      (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ k))) :=
    (fA.mono fun i h ↦ by omega).update (by omega) (by omega)
  obtain ⟨st₅, ready₅⟩ := rt_keep st ready fB fun i h ↦ by unfold bfsDist74 at mb ⊢; omega
  have depth : Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ k)))
      (bfsDepth74 n) k := by
    unfold Holds bfsDepth74
    rw [Nat.add_zero, cellUpdate_same]
  have seedCells : ∀ v : Fin n,
      Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ k)))
        (bfsSeed74 n + v) (if (v : ℕ) = a then 1 else 0) := by
    intro v
    unfold Holds bfsSeed74
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact marks v
  refine MemSpec.mono (hbfs.spec ctx _ (fun v : Fin n ↦ if (v : ℕ) = a then 1 else 0) k hk
    (fun v ↦ by split <;> omega) st₅.dirs.dir st₅.input ready₅ depth seedCells) ?_
  rintro c₆ m₆ ⟨dist, sStat, sLow, sMid, sHigh, cB⟩
  obtain ⟨g1, s1⟩ := rt_mask1 ctx.graph a
  rw [g1, s1] at dist
  refine ⟨dist, ready₅.of_same sStat, st₅.of_bfs_frame sLow sMid, ?_, by omega⟩
  exact (fB.mono fun i h ↦ by omega).trans
    ((FrameOn.of_bfs sLow sMid sHigh).mono fun i h ↦ by unfold bfsDist74 at mb h; omega)

@[expose] public def rtTypedPart (bfs : Stmt) (C : ℕ) : Stmt :=
  .seq (copyWordCell dir74N (C + 12))
  (.seq (addConstCell (C + 13) (dir74Base .bfsWork) 17)
  (.seq (bumpCell (C + 13) (C + 13) dir74N 1)
  (.seq (addConstCell (C + 14) (dir74Base .staticData) 16)
  (.seq (addConstCell (C + 15) (dir74Base .bfsWork) 16)
  (.seq (rtMark2Loop C)
  (.seq (storeConstCell 1 (C + 17))
  (.seq (storeWordDeref (C + 17) (dir74Base .bfsWork) 0)
  (.seq bfs (rtBitPart C)))))))))

public theorem rtTypedPart_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    {C P lo hi : ℕ} {dd : Fin n → ℕ}
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (outLo : regionBase n .bfsWork + seg n ≤ P) (outFit : P + n < 2 ^ wordWidth 96 n)
    (loFit : lo < 2 ^ wordWidth 96 n) (hiFit : hi < 2 ^ wordWidth 96 n)
    (dLe : ∀ v, dd v ≤ n) (dCells : ∀ v : Fin n, Holds m (bfsDist74 n + v) (dd v))
    (wpCell : Holds m (C + 1) P) (loCell : Holds m (C + 4) lo) (hiCell : Holds m (C + 5) hi) :
    MemSpec (rtTypedPart bfs C) m fun c m' ↦
      (∀ s : Fin n, Holds m' (P + s) (decide (seedDist ctx.graph
        {v | dd v < n ∧ lo ≤ ctx.kind v ∧ ctx.kind v < hi} 1 s < n)).toNat) ∧
      Holds m' (C + 1) (P + n) ∧ BfsReady74 ctx.point m' ∧ Static74 m' ctx L ∧
      FrameOn (fun i ↦ i < 128 ∨ i = C + 1 ∨ (C + 12 ≤ i ∧ i < C + 19) ∨ (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨ (P ≤ i ∧ i < P + n))
        m m' ∧
      c ≤ T n + 127 * n + 64 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  have cap := static74Cells_le_seg n
  have q := quadratic_le_seg n
  have nseg : n + 17 < seg n := by nlinarith
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  have dW := dB .bfsWork
  have dS := dB .staticData
  have hdW : dir74Base .bfsWork = 228 := rfl
  have hdS : dir74Base .staticData = 227 := rfl
  have hN : dir74N = 193 := rfl
  have kind0 : ∀ v : Fin n, Holds m (regionBase n .staticData + 16 + v) (ctx.kind v) :=
    fun v ↦ by
      have := st.kind v
      rwa [stVec_zero] at this
  have kindLt : ∀ v : Fin n, ctx.kind v < 36 := fun v ↦ by
    have := (st.read_kind v).2
    rwa [← st.kind_eq] at this
  unfold rtTypedPart
  mstep copyWordCell_spec (by vr_read dN)
  mstep addConstCell_spec (by vr_read dW)
  mstep bumpCell_spec (by vr_read) (by vr_read dN)
  mstep addConstCell_spec (by vr_read dS)
  mstep addConstCell_spec (by vr_read dW)
  refine MemSpec.bind (rtMark2Loop_spec (K0 := regionBase n .staticData + 16)
    (Sd := regionBase n .bfsWork + 16) (Dd := regionBase n .bfsWork + 17 + 1 * n)
    (d := dd) (kind := ctx.kind)
    (by omega) (by omega) (by omega) (by omega) (by omega) loFit hiFit
    (fun v ↦ by have := dLe v; omega) (fun v ↦ by have := kindLt v; omega)
    (by vr_read dN)
    (fun v ↦ by
      have h := dCells v
      unfold bfsDist74 at h
      simp (disch := omega) only [Holds, cellUpdate_other]
      rw [show regionBase n .bfsWork + 17 + 1 * n + v = regionBase n .bfsWork + 16 + (n + 1) + v
        by omega]
      exact h)
    (fun v ↦ by vr_read kind0 v)
    (by vr_read loCell) (by vr_read hiCell) (by vr_read) (by vr_read) (by vr_read)
    (by vr_read)) ?_
  rintro k₆ m₆ ⟨marks, f₆, c₆⟩
  have fA : FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨
      (regionBase n .bfsWork + 16 ≤ i ∧ i < regionBase n .bfsWork + 16 + n)) m m₆ := by
    refine FrameOn.trans ?_ (f₆.mono fun i h ↦ by omega)
    vr_frame
  have w6 : Holds m₆ (dir74Base .bfsWork) (regionBase n .bfsWork) := by
    unfold Holds
    rw [fA.read (i := dir74Base .bfsWork) (by omega) (by omega)]
    exact dW
  mstep storeConstCell_spec (k := 1) (dst := C + 17)
  mstep storeWordDeref_spec (p := regionBase n .bfsWork) (by vr_read) (by vr_read w6)

  let b : Fin n → Bool := fun v ↦ rtMark2Bit n lo hi (dd v) (ctx.kind v)
  have fB : FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨
      (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + 16 + n)) m
      (cellUpdate (cellUpdate m₆ (C + 17) (.word (BitVec.ofNat _ 1)))
        (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ 1))) :=
    ((fA.mono fun i h ↦ by omega).update (by omega) (by omega)).update (by omega) (by omega)
  obtain ⟨st₇, ready₇⟩ := rt_keep st ready fB fun i h ↦ by unfold bfsDist74 at mb ⊢; omega
  have depth : Holds (cellUpdate (cellUpdate m₆ (C + 17) (.word (BitVec.ofNat _ 1)))
      (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ 1))) (bfsDepth74 n) 1 := by
    unfold Holds bfsDepth74
    simp only [Nat.add_zero, cellUpdate_same]
  have seedCells : ∀ v : Fin n,
      Holds (cellUpdate (cellUpdate m₆ (C + 17) (.word (BitVec.ofNat _ 1)))
        (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ 1)))
        (bfsSeed74 n + v) (if b v then 1 else 0) := by
    intro v
    unfold Holds bfsSeed74
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact marks v
  refine MemSpec.bind (hbfs.spec ctx _ (fun v ↦ if b v then 1 else 0) 1 (by omega)
    (fun v ↦ by split <;> omega) st₇.dirs.dir st₇.input ready₇ depth seedCells) ?_
  rintro c₈ m₈ ⟨dist, sStat, sLow, sMid, sHigh, cB⟩
  obtain ⟨g2, s2⟩ := rt_maskBool ctx.graph b
  rw [g2, s2] at dist
  have st₈ := st₇.of_bfs_frame sLow sMid
  have ready₈ := ready₇.of_same sStat
  have fBfs := FrameOn.of_bfs sLow sMid sHigh
  have wp8 : Holds m₈ (C + 1) P := by
    unfold Holds
    rw [fBfs.read (i := C + 1) (by omega) (by omega), fB.read (i := C + 1) (by omega) (by omega)]
    exact wpCell
  refine MemSpec.mono (rtBitPart_spec st₈ ready₈ lowC highC outLo outFit
    (fun v ↦ seedDist_le _ _ _ v) dist wp8) ?_
  rintro k₉ m₉ ⟨bits, wp9, ready₉, st₉, f₉, c₉⟩
  have seeds : {v | b v = true} = {v | dd v < n ∧ lo ≤ ctx.kind v ∧ ctx.kind v < hi} := by
    ext v
    simp only [b, rtMark2Bit, Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rw [seeds] at bits
  refine ⟨bits, wp9, ready₉, st₉, ?_, by omega⟩
  exact (fB.mono fun i h ↦ by omega).trans
    ((fBfs.mono fun i h ↦ by unfold bfsDist74 at mb h; omega).trans (f₉.mono fun i h ↦ by omega))

@[expose] public def rtColumn (bfs : Stmt) (C : ℕ) : Stmt :=
  .seq (rtSource bfs C) (iteCell (C + 3) (rtBitPart C) (rtTypedPart bfs C))

@[expose] public def rtColumnSteps (T : ℕ → ℕ) (n : ℕ) : ℕ := 2 * T n + 160 * (n + 1)

@[expose] public def rtColumnW (n C P : ℕ) (i : ℕ) : Prop :=
  i < 128 ∨ i = C + 1 ∨ (C + 12 ≤ i ∧ i < C + 19) ∨ (256 ≤ i ∧ i < seg n) ∨
    (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨ (P ≤ i ∧ i < P + n)

public theorem rtColumn_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    {C P k lo hi : ℕ} {nbr : Bool} (a : Fin n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (outLo : regionBase n .bfsWork + seg n ≤ P) (outFit : P + n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (aCell : Holds m C a) (wpCell : Holds m (C + 1) P) (kCell : Holds m (C + 2) k)
    (nbrCell : m (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (C + 4) lo) (hiCell : Holds m (C + 5) hi) :
    MemSpec (rtColumn bfs C) m fun c m' ↦
      (∀ s : Fin n, Holds m' (P + s) (repColumnBit ctx.graph ctx.kind nbr lo hi k a s).toNat) ∧
      Holds m' (C + 1) (P + n) ∧ BfsReady74 ctx.point m' ∧ Static74 m' ctx L ∧
      FrameOn (rtColumnW n C P) m m' ∧ c ≤ rtColumnSteps T n := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have one : 1 < 2 ^ wordWidth 96 n := by omega
  unfold rtColumn
  refine MemSpec.bind (rtSource_spec hbfs a st ready lowC highC hk aCell kCell) ?_
  rintro c₁ m₁ ⟨dist, ready₁, st₁, f₁, cost₁⟩
  have rd : ∀ j, C + 1 ≤ j → j ≤ C + 5 → m₁ (BitVec.ofNat _ j) = m (BitVec.ofNat _ j) :=
    fun j h1 h2 ↦ f₁.read (by omega) (by omega)
  have wp1 : Holds m₁ (C + 1) P := by
    unfold Holds; rw [rd (C + 1) (by omega) (by omega)]; exact wpCell
  have lo1 : Holds m₁ (C + 4) lo := by
    unfold Holds; rw [rd (C + 4) (by omega) (by omega)]; exact loCell
  have hi1 : Holds m₁ (C + 5) hi := by
    unfold Holds; rw [rd (C + 5) (by omega) (by omega)]; exact hiCell
  have nbr1 : m₁ (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ nbr)) := by
    rw [rd (C + 3) (by omega) (by omega)]; exact nbrCell
  cases nbr with
  | false =>
    refine MemSpec.mono (iteCell_zero_spec nbr1 (rtBitPart_spec st₁ ready₁ lowC highC outLo
      outFit (fun v ↦ seedDist_le _ _ _ v) dist wp1)) ?_
    rintro _ m₂ ⟨k₀, rfl, bits, wp, ready₂, st₂, f₂, c₂⟩
    refine ⟨fun s ↦ ?_, wp, ready₂, st₂, ?_, ?_⟩
    · have e : repColumnBit ctx.graph ctx.kind false lo hi k a s =
          decide (seedDist ctx.graph {a} k s < n) := ite_eq_right Bool.false_ne_true
      rw [e]
      exact bits s
    · exact (f₁.mono fun i h ↦ by unfold rtColumnW; omega).trans
        (f₂.mono fun i h ↦ by unfold rtColumnW; omega)
    · unfold rtColumnSteps
      omega
  | true =>
    refine MemSpec.mono (iteCell_nonzero_spec nbr1 (one_ne_zero_bitvec one)
      (rtTypedPart_spec hbfs (dd := fun v ↦ seedDist ctx.graph {a} k v) st₁ ready₁ lowC highC
        outLo outFit loFit hiFit (fun v ↦ seedDist_le _ _ _ v) dist wp1 lo1 hi1)) ?_
    rintro _ m₂ ⟨k₀, rfl, bits, wp, ready₂, st₂, f₂, c₂⟩
    refine ⟨fun s ↦ ?_, wp, ready₂, st₂, ?_, ?_⟩
    · have e : repColumnBit ctx.graph ctx.kind true lo hi k a s =
          decide (seedDist ctx.graph
            {v | seedDist ctx.graph {a} k v < n ∧ lo ≤ ctx.kind v ∧ ctx.kind v < hi} 1 s < n) :=
        ite_eq_left rfl
      rw [e]
      exact bits s
    · exact (f₁.mono fun i h ↦ by unfold rtColumnW; omega).trans
        (f₂.mono fun i h ↦ by unfold rtColumnW; omega)
    · unfold rtColumnSteps
      omega

@[expose] public def rtRowBody (bfs : Stmt) (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 7) 0 C)
  (.seq (rtColumn bfs C)
  (.seq (addConstCell (C + 7) (C + 7) 1) (subConstCell (C + 6) (C + 6) 1)))

@[expose] public def repTable74 (bfs : Stmt) (C : ℕ) : Stmt := whileCell (C + 6) (rtRowBody bfs C)

@[expose] public def repTableW (n C P q : ℕ) (i : ℕ) : Prop :=
  i < 128 ∨ i = C ∨ i = C + 1 ∨ i = C + 6 ∨ i = C + 7 ∨ (C + 12 ≤ i ∧ i < C + 19) ∨
    (256 ≤ i ∧ i < seg n) ∨ (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨
    (P ≤ i ∧ i < P + q * n)

@[expose] public def repTableSteps (T : ℕ → ℕ) (n q : ℕ) : ℕ := q * (2 * T n + 190 * (n + 1)) + 3

@[expose] public def RepTableState {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (C P A q : ℕ) (bit : Fin q → Fin n → Bool) (m : Mem (wordWidth 96 n)) (i : ℕ)
    (m' : Mem (wordWidth 96 n)) : Prop :=
  i ≤ q ∧ Holds m' (C + 6) i ∧ Holds m' (C + 7) (A + (q - i)) ∧
    Holds m' (C + 1) (P + (q - i) * n) ∧
    (∀ ℓ : Fin q, (ℓ : ℕ) < q - i → ∀ s : Fin n, Holds m' (P + ℓ * n + s) (bit ℓ s).toNat) ∧
    BfsReady74 ctx.point m' ∧ Static74 m' ctx L ∧ FrameOn (repTableW n C P q) m m'

public theorem repTable74_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    {C P A q k lo hi : ℕ} {nbr : Bool} (ids : Fin q → Fin n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (outLo : regionBase n .bfsWork + seg n ≤ P) (outFit : P + q * n < 2 ^ wordWidth 96 n)
    (idsLo : regionBase n .bfsWork + seg n ≤ A) (idsFit : A + q < 2 ^ wordWidth 96 n)
    (disj : A + q ≤ P ∨ P + q * n ≤ A)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (idCells : ∀ ℓ : Fin q, Holds m (A + ℓ) (ids ℓ))
    (wpCell : Holds m (C + 1) P) (kCell : Holds m (C + 2) k)
    (nbrCell : m (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (C + 4) lo) (hiCell : Holds m (C + 5) hi)
    (qCell : Holds m (C + 6) q) (ipCell : Holds m (C + 7) A) :
    MemSpec (repTable74 bfs C) m fun c m' ↦
      (∀ (ℓ : Fin q) (s : Fin n), Holds m' (P + ℓ * n + s)
        (repColumnBit ctx.graph ctx.kind nbr lo hi k (ids ℓ) s).toNat) ∧
      Holds m' (C + 1) (P + q * n) ∧
      BfsReady74 ctx.point m' ∧ Static74 m' ctx L ∧ FrameOn (repTableW n C P q) m m' ∧
      c ≤ repTableSteps T n q := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  let bit : Fin q → Fin n → Bool := fun ℓ s ↦ repColumnBit ctx.graph ctx.kind nbr lo hi k (ids ℓ) s
  refine MemSpec.mono (MemSpec.countdown_const (c := rtColumnSteps T n + 19)
    (RepTableState ctx L C P A q bit m) (by omega) ?_ ?_ (N := q) ?_) ?_
  · rintro i m' ⟨hle, hc', -⟩
    exact ⟨by omega, hc'⟩
  · rintro i m₁ ⟨hle, h6, h7, h1, rows, ready₁, st₁, f⟩

    have hj : q - (i + 1) < q := by omega
    let ℓ₀ : Fin q := ⟨q - (i + 1), hj⟩
    have hjn : (q - (i + 1)) * n + n ≤ q * n := by
      have := Nat.mul_le_mul_right n (show q - (i + 1) + 1 ≤ q by omega)
      rwa [Nat.succ_mul] at this
    have hqi : (q - i) * n = (q - (i + 1)) * n + n := by
      rw [show q - i = q - (i + 1) + 1 by omega, Nat.succ_mul]
    have rid : Holds m₁ (A + (q - (i + 1))) (ids ℓ₀) := by
      unfold Holds
      rw [f.read (i := A + (q - (i + 1))) (by omega) (by unfold repTableW; omega)]
      exact idCells ℓ₀
    have rm : ∀ j, C + 2 ≤ j → j ≤ C + 5 → m₁ (BitVec.ofNat _ j) = m (BitVec.ofNat _ j) :=
      fun j h1 h2 ↦ f.read (by omega) (by unfold repTableW; omega)
    have k1 : Holds m₁ (C + 2) k := by
      unfold Holds; rw [rm (C + 2) (by omega) (by omega)]; exact kCell
    have nbr1 : m₁ (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ nbr)) := by
      rw [rm (C + 3) (by omega) (by omega)]; exact nbrCell
    have lo1 : Holds m₁ (C + 4) lo := by
      unfold Holds; rw [rm (C + 4) (by omega) (by omega)]; exact loCell
    have hi1 : Holds m₁ (C + 5) hi := by
      unfold Holds; rw [rm (C + 5) (by omega) (by omega)]; exact hiCell
    unfold rtRowBody
    mstep derefWordCell_spec (p := A + (q - (i + 1))) h7 (by vr_read rid)
    have fC : FrameOn (fun x ↦ x = C) m₁
        (cellUpdate m₁ C (.word (BitVec.ofNat _ (ids ℓ₀)))) :=
      (FrameOn.refl _ _).update (by omega) rfl
    obtain ⟨st₂, ready₂⟩ := rt_keep st₁ ready₁ fC fun x h ↦ by omega
    refine MemSpec.bind (rtColumn_spec hbfs (ids ℓ₀) (P := P + (q - (i + 1)) * n) st₂ ready₂
      lowC highC (by omega) (by omega) hk loFit hiFit (by vr_read) (by vr_read h1)
      (by vr_read k1) (by vr_read nbr1) (by vr_read lo1) (by vr_read hi1)) ?_
    rintro c₃ m₃ ⟨bits, wp3, ready₃, st₃, f₃, cost₃⟩
    have r7 : Holds m₃ (C + 7) (A + (q - (i + 1))) := by
      unfold Holds
      rw [f₃.read (i := C + 7) (by omega) (by unfold rtColumnW; omega)]
      vr_read h7
    have r6 : Holds m₃ (C + 6) (i + 1) := by
      unfold Holds
      rw [f₃.read (i := C + 6) (by omega) (by unfold rtColumnW; omega)]
      vr_read h6
    mstep addConstCell_spec r7
    mlast subConstCell_spec (by vr_read r6)
    have fE : FrameOn (fun x ↦ x = C + 6 ∨ x = C + 7) m₃
        (cellUpdate (cellUpdate m₃ (C + 7)
          (.word (BitVec.ofNat _ (A + (q - (i + 1)) + 1)))) (C + 6)
          (.word (BitVec.ofNat _ (i + 1 - 1)))) := by
      vr_frame
    obtain ⟨st₄, ready₄⟩ := rt_keep st₃ ready₃ fE fun x h ↦ by omega
    refine ⟨⟨by omega, by vr_val, by vr_val, ?_, fun ℓ hℓ s ↦ ?_, ready₄, st₄, ?_⟩, by omega⟩
    · simp (disch := omega) only [Holds, cellUpdate_other]
      rw [hqi, ← Nat.add_assoc]
      exact wp3
    · have hs := s.isLt
      have hq1 : (ℓ : ℕ) * n + n ≤ q * n := by
        have := Nat.mul_le_mul_right n (show (ℓ : ℕ) + 1 ≤ q by omega)
        rwa [Nat.succ_mul] at this
      unfold Holds
      rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega)]
      by_cases hl : (ℓ : ℕ) = q - (i + 1)
      · obtain rfl : ℓ = ℓ₀ := Fin.ext hl
        exact bits s
      · have hlt : (ℓ : ℕ) < q - (i + 1) := by omega
        have hl1 : (ℓ : ℕ) * n + n ≤ (q - (i + 1)) * n := by
          have := Nat.mul_le_mul_right n (show (ℓ : ℕ) + 1 ≤ q - (i + 1) by omega)
          rwa [Nat.succ_mul] at this
        rw [f₃.read (i := P + ℓ * n + s) (by omega) (by unfold rtColumnW; omega),
          cellUpdate_other _ _ (by omega) (by omega) (by omega)]
        exact rows ℓ hlt s
    · refine (f.trans ((fC.mono fun x h ↦ by unfold repTableW; omega).trans
        ((f₃.mono fun x h ↦ ?_).trans (fE.mono fun x h ↦ by unfold repTableW; omega))))
      unfold rtColumnW at h
      unfold repTableW
      omega
  · refine ⟨le_rfl, qCell, by simpa using ipCell, by simpa using wpCell,
      fun ℓ hℓ ↦ by omega, ready, st, FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, wp, rows, ready', st', f'⟩, hc⟩
    refine ⟨fun ℓ s ↦ rows ℓ (by omega) s, by simpa using wp, ready', st', f', ?_⟩
    unfold repTableSteps rtColumnSteps at *
    nlinarith

public theorem repTable74_family_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    {C P A q : ℕ} {r : ℤ} (hr : 1 ≤ r) (f : RoundRowFamily) (ids : Fin q → Fin n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (outLo : regionBase n .bfsWork + seg n ≤ P) (outFit : P + q * n < 2 ^ wordWidth 96 n)
    (idsLo : regionBase n .bfsWork + seg n ≤ A) (idsFit : A + q < 2 ^ wordWidth 96 n)
    (disj : A + q ≤ P ∨ P + q * n ≤ A)
    (hk : (r - 1).toNat < 2 ^ wordWidth 96 n) (loFit : (repParams f).2.1 < 2 ^ wordWidth 96 n)
    (hiFit : (repParams f).2.2 < 2 ^ wordWidth 96 n)
    (idCells : ∀ ℓ : Fin q, Holds m (A + ℓ) (ids ℓ))
    (wpCell : Holds m (C + 1) P) (kCell : Holds m (C + 2) (r - 1).toNat)
    (nbrCell : m (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ (repParams f).1)))
    (loCell : Holds m (C + 4) (repParams f).2.1) (hiCell : Holds m (C + 5) (repParams f).2.2)
    (qCell : Holds m (C + 6) q) (ipCell : Holds m (C + 7) A) :
    MemSpec (repTable74 bfs C) m fun c m' ↦
      (∀ (ℓ : Fin q) (s : Fin n), Holds m' (P + ℓ * n + s)
        (roundBallBit ctx.graph ctx.kind r f s (ids ℓ)).toNat) ∧
      Holds m' (C + 1) (P + q * n) ∧
      BfsReady74 ctx.point m' ∧ Static74 m' ctx L ∧ FrameOn (repTableW n C P q) m m' ∧
      c ≤ repTableSteps T n q := by
  refine MemSpec.mono (repTable74_spec hbfs ids st ready lowC highC outLo outFit idsLo idsFit
    disj hk loFit hiFit idCells wpCell kCell nbrCell loCell hiCell qCell ipCell) ?_
  rintro c m' ⟨bits, rest⟩
  refine ⟨fun ℓ s ↦ ?_, rest⟩
  rw [← repColumnBit_eq ctx.graph ctx.kind hr f (ids ℓ) s]
  exact bits ℓ s

public theorem repTable74_bfs74_paper {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {C P A q : ℕ} (j : ℕ) (f : RoundRowFamily) (ids : Fin q → Fin n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (outLo : regionBase n .bfsWork + seg n ≤ P) (outFit : P + q * n < 2 ^ wordWidth 96 n)
    (idsLo : regionBase n .bfsWork + seg n ≤ A) (idsFit : A + q < 2 ^ wordWidth 96 n)
    (disj : A + q ≤ P ∨ P + q * n ≤ A)
    (hk : (ctx.radius j - 1).toNat < 2 ^ wordWidth 96 n)
    (loFit : (repParams f).2.1 < 2 ^ wordWidth 96 n)
    (hiFit : (repParams f).2.2 < 2 ^ wordWidth 96 n)
    (idCells : ∀ ℓ : Fin q, Holds m (A + ℓ) (ids ℓ))
    (wpCell : Holds m (C + 1) P) (kCell : Holds m (C + 2) (ctx.radius j - 1).toNat)
    (nbrCell : m (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ (repParams f).1)))
    (loCell : Holds m (C + 4) (repParams f).2.1) (hiCell : Holds m (C + 5) (repParams f).2.2)
    (qCell : Holds m (C + 6) q) (ipCell : Holds m (C + 7) A) :
    MemSpec (repTable74 bfs74 C) m fun c m' ↦
      (∀ (ℓ : Fin q) (s : Fin n), Holds m' (P + ℓ * n + s)
        (roundBallBit ctx.graph ctx.kind (ctx.radius j) f s (ids ℓ)).toNat) ∧
      (∀ (ℓ : Fin q) (i : Fin ((2 * ctx.σ + 1) * n)), ctx.tag i = f →
        Holds m' (P + ℓ * n + ctx.center i) (ctx.rowMatrix j i (ids ℓ)).toNat) ∧
      Holds m' (C + 1) (P + q * n) ∧
      BfsReady74 ctx.point m' ∧ Static74 m' ctx L ∧ FrameOn (repTableW n C P q) m m' ∧
      c ≤ repTableSteps (bfsSteps74 bs74CB) n q := by
  have hr : 1 ≤ ctx.radius j := ctx.radius_spec.1 j
  refine MemSpec.mono (repTable74_family_spec bfs74_core hr f ids st ready lowC highC outLo
    outFit idsLo idsFit disj hk loFit hiFit idCells wpCell kCell nbrCell loCell hiCell qCell
    ipCell) ?_
  rintro c m' ⟨bits, rest⟩
  refine ⟨bits, fun ℓ i hi ↦ ?_, rest⟩
  have := bits ℓ (ctx.center i)
  rw [← hi] at this
  exact this

public theorem repTableSteps_bfs74 (n q : ℕ) :
    repTableSteps (bfsSteps74 bs74CB) n q =
      q * (2 * (126698 * (n + 1) * (Nat.clog 2 (n + 2) + 1)) + 190 * (n + 1)) + 3 := by
  unfold repTableSteps bfsSteps74
  rw [bs74CB_eq]

end ImproveAudit

#print axioms ImproveAudit.repColumnBit_eq
#print axioms ImproveAudit.rtMark1Loop_spec
#print axioms ImproveAudit.rtMark2Loop_spec
#print axioms ImproveAudit.rt_keep
#print axioms ImproveAudit.rtBitPart_spec
#print axioms ImproveAudit.rtSource_spec
#print axioms ImproveAudit.rtTypedPart_spec
#print axioms ImproveAudit.rtColumn_spec
#print axioms ImproveAudit.repTable74_spec
#print axioms ImproveAudit.repTable74_family_spec
#print axioms ImproveAudit.repTable74_bfs74_paper
#print axioms ImproveAudit.repTableSteps_bfs74
