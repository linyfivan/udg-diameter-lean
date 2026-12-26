module

public import BeyondImp037SmallDriverAudit
public import Small74LoopAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037SmPiece

open BaselineAudit UDG.Ram Finset BeyondImp037SmallPattern BeyondImp037SmallEval
  BeyondImp037SmallTree BeyondImp037SmallDriver BeyondImp037SmallBridge BeyondImp035Partition
  BeyondImp037Param

@[expose] public def smWp37 (n x : ℕ) : Prop :=
  (40 ≤ x ∧ x < 128) ∨ smWp n x

@[expose] public def smW37 (n x : ℕ) : Prop :=
  (40 ≤ x ∧ x < 128) ∨ smW n x

public theorem smWp37_sub {n x : ℕ} (h : smWp37 n x ∨ x = 208) : smW37 n x := by
  unfold smWp37 smWp at h
  unfold smW37 smW
  omega

public theorem smWp_sub37 {n x : ℕ} (h : smWp n x) : smWp37 n x := Or.inr h

public theorem sm37_static {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m0 m : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : Static74 m0 ctx L) (f : FrameOn W m0 m)
    (sub : ∀ x, W x → smW37 n x) : Static74 m ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have e1 : low74Dir = 192 := rfl
  have e2 : cstackBase = 256 := rfl
  have e3 : dir74Ans = 208 := rfl
  refine h.of_frameOn (by omega) (f.mono sub) (fun i li ui ne hw ↦ ?_) (fun i li ui hw ↦ ?_)
    (fun i li ui hw ↦ ?_)
  all_goals
    unfold smW37 smW at hw
    omega

public theorem sm37_ready {n : ℕ} {point : Fin n → ℝ × ℝ} {m0 m : Mem (wordWidth 96 n)}
    {W : ℕ → Prop} (h : BfsReady74 point m0) (f : FrameOn W m0 m) (sub : ∀ x, W x → smW37 n x) :
    BfsReady74 point m := by
  refine h.of_frameOn (f.mono sub) fun i li ui hw ↦ ?_
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have q2 := quadratic_le_seg n
  have big : 31 * (n + 1) + 48 ≤ seg n := by nlinarith
  have st := bp74Static_eq n
  have hp : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  unfold smW37 smW at hw
  omega

public theorem top_pos37 {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ D : ℕ)
    (i0 : Fin L.B) {p : Fin L.count} (hs : Small35 L D p) (hsq : D ^ 2 ≤ n) :
    0 < ((smOutside37 L p).image (projKey L G Δ i0 (L.pieceBd p))).card := by
  have hlt : (L.piece p).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_lt_of_le hs.1 hsq
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hmem : t ∈ smOutside37 L p := (mem_smOutside37 L).mpr fun e ↦ ht (L.mem_piece.mpr e)
  exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hmem⟩

public theorem top_pos37_of_eq {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ D : ℕ)
    (i0 : Fin L.B) {p : Fin L.count} {top : ℕ} (hs : Small35 L D p) (hsq : D ^ 2 ≤ n)
    (htop : top = ((smOutside37 L p).image (projKey L G Δ i0 (L.pieceBd p))).card) : 0 < top :=
  htop ▸ top_pos37 L G Δ D i0 hs hsq

@[expose] public def smMaxBody37 : Stmt :=
  .seq (derefWordCell 117 0 119)
  (.seq (wordOpCell .lt 120 118 119)
  (.seq (ccSel 120 119 118)
  (.seq (addConstCell 117 117 1) (subConstCell 116 116 1))))

@[expose] public def smMaxLoop37 : Stmt := whileCell 116 smMaxBody37

@[expose] public def smMax37 : Stmt :=
  .seq (copyWordCell 54 116) (.seq (copyWordCell 55 117) (.seq (storeConstCell 0 118) smMaxLoop37))

@[expose] public def smPre37Max (v : ℕ → ℕ) (j : ℕ) : ℕ := (range j).sup v

public theorem smPre37Max_succ (v : ℕ → ℕ) (j : ℕ) :
    smPre37Max v (j + 1) = max (smPre37Max v j) (v j) := by
  unfold smPre37Max
  rw [Finset.range_add_one, Finset.sup_insert]
  exact max_comm _ _

public theorem smPre37Max_le {v : ℕ → ℕ} {j V : ℕ} (h : ∀ i, i < j → v i ≤ V) :
    smPre37Max v j ≤ V :=
  Finset.sup_le fun i hi ↦ h i (Finset.mem_range.mp hi)

public theorem smMaxBody37_spec {w OUT j V c i : ℕ} {v : ℕ → ℕ} {m : Mem w}
    (hw : 256 ≤ 2 ^ w) (hV : V < 2 ^ w) (vle : v j ≤ V) (cle : c ≤ V)
    (c116 : Holds m 116 (i + 1)) (c117 : Holds m 117 (OUT + j)) (c118 : Holds m 118 c)
    (cv : Holds m (OUT + j) (v j)) :
    MemSpec smMaxBody37 m fun k m' ↦
      Holds m' 116 i ∧ Holds m' 117 (OUT + (j + 1)) ∧ Holds m' 118 (max c (v j)) ∧
      FrameOn (fun x ↦ 116 ≤ x ∧ x < 121) m m' ∧ k ≤ 33 := by
  unfold smMaxBody37
  mstep derefWordCell_spec (off := 0) c117 (by vr_read cv)
  mstep wordOpCell_spec (op := .lt) (dst := 120) (by vr_read c118) (cellUpdate_same _ _ _)
    (evalWordBinary_lt_ofNat (w := w) (a := c) (b := v j) (by omega) (by omega))
  refine MemSpec.bind (ccSel_spec (a := v j) (c := c) (b := decide (c < v j))
    (cellUpdate_same _ _ _) (by vr_read) (by vr_read c118)) ?_
  rintro k3 m3 ⟨rfl, hk3⟩
  mstep addConstCell_spec (by vr_read c117)
  mlast subConstCell_spec (a := i + 1) (k := 1) (by vr_read c116)
  refine ⟨by vr_val, by vr_val, ?_, by vr_frame, by omega⟩
  simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same]
  refine holds_word_congr ?_
  by_cases h : c < v j
  · simp [h, max_eq_right h.le]
  · simp [h, max_eq_left (not_lt.mp h)]

public theorem smMaxLoop37_spec {w OUT k V : ℕ} {v : ℕ → ℕ} {m : Mem w}
    (hw : 256 ≤ 2 ^ w) (hV : V < 2 ^ w) (vle : ∀ j, j < k → v j ≤ V)
    (oLo : 121 ≤ OUT) (oHi : OUT + k < 2 ^ w)
    (c116 : Holds m 116 k) (c117 : Holds m 117 OUT) (c118 : Holds m 118 0)
    (cv : ∀ j, j < k → Holds m (OUT + j) (v j)) :
    MemSpec smMaxLoop37 m fun c m' ↦
      Holds m' 118 (smPre37Max v k) ∧ FrameOn (fun x ↦ 116 ≤ x ∧ x < 121) m m' ∧
      c ≤ 37 * k + 3 := by
  let Inv : ℕ → Mem w → ℕ → Prop := fun i m' a ↦
    i ≤ k ∧ Holds m' 116 i ∧ Holds m' 117 (OUT + (k - i)) ∧
      Holds m' 118 (smPre37Max v (k - i)) ∧ FrameOn (fun x ↦ 116 ≤ x ∧ x < 121) m m' ∧
      a + 37 * i ≤ 37 * k
  have start : Inv k m 0 := by
    refine ⟨le_rfl, c116, by simpa using c117, ?_, FrameOn.refl _ _, by omega⟩
    simpa [smPre37Max] using c118
  refine MemSpec.mono (MemSpec.whileCell_acc (body := smMaxBody37) Inv (by omega)
    (fun i m' a hI ↦ ⟨by have := hI.1; omega, hI.2.1⟩) ?_ start) ?_
  · rintro i m' a ⟨hi, h116, h117, h118, hf, ha⟩
    have hj : k - (i + 1) < k := by omega
    have cv' : Holds m' (OUT + (k - (i + 1))) (v (k - (i + 1))) :=
      (cv _ hj).frameOn hf (by omega) (by omega)
    refine MemSpec.mono (smMaxBody37_spec (V := V) hw hV (vle _ hj)
      (smPre37Max_le fun x hx ↦ vle x (by omega)) h116 h117 h118 cv') ?_
    rintro c m'' ⟨g116, g117, g118, gf, gc⟩
    refine ⟨by omega, g116, ?_, ?_, hf.trans gf, by omega⟩
    · rw [show k - i = k - (i + 1) + 1 by omega]; exact g117
    · rw [show k - i = k - (i + 1) + 1 by omega, smPre37Max_succ]; exact g118
  · rintro c m' ⟨a', ⟨-, -, -, h118, hf, ha⟩, hc⟩
    refine ⟨by simpa using h118, hf, by omega⟩

public theorem smMax37_spec {w OUT k V : ℕ} {v : ℕ → ℕ} {m : Mem w}
    (hw : 256 ≤ 2 ^ w) (hV : V < 2 ^ w) (vle : ∀ j, j < k → v j ≤ V)
    (oLo : 121 ≤ OUT) (oHi : OUT + k < 2 ^ w)
    (c54 : Holds m 54 k) (c55 : Holds m 55 OUT)
    (cv : ∀ j, j < k → Holds m (OUT + j) (v j)) :
    MemSpec smMax37 m fun c m' ↦
      Holds m' 118 (smPre37Max v k) ∧ FrameOn (fun x ↦ 116 ≤ x ∧ x < 121) m m' ∧
      c ≤ 37 * k + 14 := by
  unfold smMax37
  mstep copyWordCell_spec c54
  mstep copyWordCell_spec (by vr_read c55)
  mstep storeConstCell_spec (k := 0) (dst := 118)
  refine MemSpec.mono (smMaxLoop37_spec (V := V) hw hV vle oLo oHi (by vr_read) (by vr_read)
    (by vr_read) (fun j hj ↦ by vr_read (cv j hj))) ?_
  rintro c m' ⟨h118, hf, hc⟩
  refine ⟨h118, ?_, by omega⟩
  have f0 : FrameOn (fun x ↦ 116 ≤ x ∧ x < 121) m
      (cellUpdate (cellUpdate (cellUpdate m 116 (.word (BitVec.ofNat w k))) 117
        (.word (BitVec.ofNat w OUT))) 118 (.word (BitVec.ofNat w 0))) := by vr_frame
  exact f0.trans hf

@[expose] public def smAnsUpd37 (e src : ℕ) : Stmt :=
  .seq (wordOpCell .lt e 208 src) (ccSel e src 208)

public theorem smAnsUpd37_spec {w e src a v : ℕ} {m : Mem w} (hw : 256 ≤ 2 ^ w)
    (he : e < 256) (hs : src < 256) (hne : e ≠ 208) (hes : e ≠ src)
    (ha : a < 2 ^ w) (hv : v < 2 ^ w) (c208 : Holds m 208 a) (cs : Holds m src v) :
    MemSpec (smAnsUpd37 e src) m fun c m' ↦
      Holds m' 208 (max a v) ∧ FrameOn (fun x ↦ x = e ∨ x = 208) m m' ∧ c ≤ 14 := by
  unfold smAnsUpd37
  mstep wordOpCell_spec (op := .lt) (dst := e) c208 cs
    (evalWordBinary_lt_ofNat (w := w) (a := a) (b := v) ha hv)
  refine MemSpec.mono (ccSel_spec (a := v) (c := a) (b := decide (a < v))
    (cellUpdate_same _ _ _) (by vr_read cs) (by vr_read c208)) ?_
  rintro k m' ⟨rfl, hk⟩
  refine ⟨?_, by vr_frame, by omega⟩
  simp only [Holds, cellUpdate_same]
  refine holds_word_congr ?_
  by_cases h : a < v
  · simp [h, max_eq_right h.le]
  · simp [h, max_eq_left (not_lt.mp h)]

@[expose] public def smSetA37 : Stmt :=
  .seq (addConstCell 120 dir74N 1)
  (.seq (bumpCell 121 (dir74Base .staticData) 120 8)
  (.seq (bumpCell 121 121 180 1)
  (.seq (derefWordCell 121 16 40)
  (.seq (copyWordCell 40 54)
  (.seq (bumpCell 121 (dir74Base .staticData) 120 13)
  (.seq (bumpCell 121 121 180 1)
  (.seq (derefWordCell 121 16 77)
  (.seq (bumpCell 121 (dir74Base .staticData) 120 14)
  (.seq (bumpCell 121 121 180 1)
  (.seq (derefWordCell 121 16 122)
  (.seq (bumpCell 121 (dir74Base .staticData) 120 7)
  (.seq (bumpCell 121 121 180 1)
  (.seq (derefWordCell 121 16 123)
  (.seq (bumpCell 41 (dir74Base .staticData) 120 3)
  (.seq (bumpCell 41 41 123 1)
  (.seq (addConstCell 41 41 16)
  (.seq (bumpCell 78 77 122 1)
  (.seq (bumpCell 89 (dir74Base .staticData) 120 44)
  (.seq (addConstCell 89 89 16)
  (.seq (mulCells 124 77 dir74N) (bumpCell 48 89 124 1)))))))))))))))))))))

public theorem smSetA37_spec {w n SBs P k lo b ps : ℕ} {m : Mem w}
    (nC : Holds m 193 n) (sC : Holds m 227 SBs) (pC : Holds m 180 P)
    (kC : Holds m (SBs + 8 * (n + 1) + P + 16) k)
    (loC : Holds m (SBs + 13 * (n + 1) + P + 16) lo)
    (bC : Holds m (SBs + 14 * (n + 1) + P + 16) b)
    (psC : Holds m (SBs + 7 * (n + 1) + P + 16) ps)
    (sLo : 256 ≤ SBs) (sHi : SBs + 16 * (n + 1) + P + 16 < 2 ^ w) :
    MemSpec smSetA37 m fun c m' ↦
      Holds m' 40 k ∧ Holds m' 54 k ∧ Holds m' 77 lo ∧ Holds m' 122 b ∧
      Holds m' 41 (SBs + 3 * (n + 1) + ps + 16) ∧ Holds m' 78 (lo + b) ∧
      Holds m' 89 (SBs + 44 * (n + 1) + 16) ∧ Holds m' 48 (SBs + 44 * (n + 1) + 16 + lo * n) ∧
      FrameOn (fun x ↦ x = 40 ∨ x = 41 ∨ x = 48 ∨ x = 54 ∨ x = 77 ∨ x = 78 ∨ x = 89 ∨
        (120 ≤ x ∧ x < 125)) m m' ∧ c ≤ 300 := by
  have hN : dir74N = 193 := rfl
  have hdS : dir74Base .staticData = 227 := rfl
  unfold smSetA37
  mstep addConstCell_spec nC
  mstep bumpCell_spec (mult := 8) (a := SBs) (b := n + 1) (by vr_read sC) (by vr_read)
  mstep bumpCell_spec (mult := 1) (a := SBs + 8 * (n + 1)) (b := P) (by vr_read) (by vr_read pC)
  mstep derefWordCell_spec (p := SBs + 8 * (n + 1) + P) (by vr_val) (by vr_read kC)
  mstep copyWordCell_spec (by vr_read)
  mstep bumpCell_spec (mult := 13) (a := SBs) (b := n + 1) (by vr_read sC) (by vr_read)
  mstep bumpCell_spec (mult := 1) (a := SBs + 13 * (n + 1)) (b := P) (by vr_read) (by vr_read pC)
  mstep derefWordCell_spec (p := SBs + 13 * (n + 1) + P) (by vr_val) (by vr_read loC)
  mstep bumpCell_spec (mult := 14) (a := SBs) (b := n + 1) (by vr_read sC) (by vr_read)
  mstep bumpCell_spec (mult := 1) (a := SBs + 14 * (n + 1)) (b := P) (by vr_read) (by vr_read pC)
  mstep derefWordCell_spec (p := SBs + 14 * (n + 1) + P) (by vr_val) (by vr_read bC)
  mstep bumpCell_spec (mult := 7) (a := SBs) (b := n + 1) (by vr_read sC) (by vr_read)
  mstep bumpCell_spec (mult := 1) (a := SBs + 7 * (n + 1)) (b := P) (by vr_read) (by vr_read pC)
  mstep derefWordCell_spec (p := SBs + 7 * (n + 1) + P) (by vr_val) (by vr_read psC)
  mstep bumpCell_spec (mult := 3) (a := SBs) (b := n + 1) (by vr_read sC) (by vr_read)
  mstep bumpCell_spec (mult := 1) (a := SBs + 3 * (n + 1)) (b := ps) (by vr_read) (by vr_read)
  mstep addConstCell_spec (a := SBs + 3 * (n + 1) + ps) (k := 16) (by vr_val)
  mstep bumpCell_spec (mult := 1) (a := lo) (b := b) (by vr_read) (by vr_read)
  mstep bumpCell_spec (mult := 44) (a := SBs) (b := n + 1) (by vr_read sC) (by vr_read)
  mstep addConstCell_spec (a := SBs + 44 * (n + 1)) (k := 16) (by vr_read)
  mstep mulCells_spec (a := lo) (b := n) (by vr_read) (by vr_read nC)
  mlast bumpCell_spec (mult := 1) (a := SBs + 44 * (n + 1) + 16) (b := lo * n) (by vr_read)
    (by vr_read)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_val, by vr_val, by vr_read,
    by vr_val, by vr_frame, by omega⟩

@[expose] public def smSetB37 : Stmt :=
  .seq (bumpCell 43 122 122 1)
  (.seq (subConstCell 43 43 1)
  (.seq (mulCells 124 dir74N dir74N)
  (.seq (bumpCell 76 178 124 1)
  (.seq (addConstCell 76 76 16)
  (.seq (bumpCell 66 76 122 2)
  (.seq (bumpCell 44 66 43 4)
  (.seq (bumpCell 82 44 43 8)
  (.seq (bumpCell 83 dir74N dir74N 9)
  (.seq (addConstCell 83 83 6)
  (.seq (mulCells 124 43 83)
  (.seq (bumpCell 69 82 124 1)
  (.seq (mulCells 124 43 dir74N)
  (.seq (bumpCell 42 69 124 1)
  (.seq (copyWordCell 42 55)
  (.seq (subConstCell 125 43 1)
  (.seq (mulCells 124 125 83)
  (.seq (bumpCell 47 82 124 1)
  (.seq (bumpCell 47 47 181 4)
  (.seq (addConstCell 47 47 6)
  (.seq (mulCells 124 125 dir74N)
  (.seq (bumpCell 49 69 124 1)
  (.seq (bumpCell 90 82 181 4) (addConstCell 90 90 6)))))))))))))))))))))))

public theorem smSetB37_spec {w n X b top N SB TR NR WB WS VB OUT : ℕ} {m : Mem w}
    (hw : 256 ≤ 2 ^ w) (hb : 1 ≤ b) (hN : N = 2 * b - 1) (hSB : SB = X + n * n + 16)
    (hTR : TR = SB + 2 * b) (hNR : NR = TR + 4 * N) (hWB : WB = NR + 8 * N)
    (hWS : WS = 10 * n + 6) (hVB : VB = WB + N * WS) (hOUT : OUT = VB + N * n)
    (nC : Holds m 193 n) (xC : Holds m 178 X) (bC : Holds m 122 b) (tC : Holds m 181 top) :
    MemSpec smSetB37 m fun c m' ↦
      Holds m' 43 N ∧ Holds m' 76 SB ∧ Holds m' 66 TR ∧ Holds m' 44 NR ∧ Holds m' 82 WB ∧
      Holds m' 83 WS ∧ Holds m' 69 VB ∧ Holds m' 42 OUT ∧ Holds m' 55 OUT ∧
      Holds m' 47 (WB + (N - 1) * WS + 4 * top + 6) ∧ Holds m' 49 (VB + (N - 1) * n) ∧
      Holds m' 90 (WB + 4 * top + 6) ∧
      FrameOn (fun x ↦ x = 42 ∨ x = 43 ∨ x = 44 ∨ x = 47 ∨ x = 49 ∨ x = 55 ∨ x = 66 ∨ x = 69 ∨
        x = 76 ∨ x = 82 ∨ x = 83 ∨ x = 90 ∨ x = 124 ∨ x = 125) m m' ∧ c ≤ 300 := by
  have hN' : dir74N = 193 := rfl
  unfold smSetB37
  mstep bumpCell_spec (mult := 1) (a := b) (b := b) bC bC
  mstep subConstCell_spec (a := b + 1 * b) (k := 1) (by vr_read)
  mstep mulCells_spec (a := n) (b := n) (by vr_read nC) (by vr_read nC)
  mstep bumpCell_spec (mult := 1) (a := X) (b := n * n) (by vr_read xC) (by vr_read)
  mstep addConstCell_spec (a := X + 1 * (n * n)) (k := 16) (by vr_read)
  mstep bumpCell_spec (mult := 2) (a := SB) (b := b) (by vr_val) (by vr_read bC)
  mstep bumpCell_spec (mult := 4) (a := TR) (b := N) (by vr_val) (by vr_val)
  mstep bumpCell_spec (mult := 8) (a := NR) (b := N) (by vr_val) (by vr_val)
  mstep bumpCell_spec (mult := 9) (a := n) (b := n) (by vr_read nC) (by vr_read nC)
  mstep addConstCell_spec (a := n + 9 * n) (k := 6) (by vr_read)
  mstep mulCells_spec (a := N) (b := WS) (by vr_val) (by vr_val)
  mstep bumpCell_spec (mult := 1) (a := WB) (b := N * WS) (by vr_val) (by vr_read)
  mstep mulCells_spec (a := N) (b := n) (by vr_val) (by vr_read nC)
  mstep bumpCell_spec (mult := 1) (a := VB) (b := N * n) (by vr_val) (by vr_read)
  mstep copyWordCell_spec (by vr_read)
  mstep subConstCell_spec (a := N) (k := 1) (by vr_val)
  mstep mulCells_spec (a := N - 1) (b := WS) (by vr_read) (by vr_val)
  mstep bumpCell_spec (mult := 1) (a := WB) (b := (N - 1) * WS) (by vr_val) (by vr_read)
  mstep bumpCell_spec (mult := 4) (a := WB + 1 * ((N - 1) * WS)) (b := top) (by vr_read)
    (by vr_read tC)
  mstep addConstCell_spec (a := WB + 1 * ((N - 1) * WS) + 4 * top) (k := 6) (by vr_read)
  mstep mulCells_spec (a := N - 1) (b := n) (by vr_read) (by vr_read nC)
  mstep bumpCell_spec (mult := 1) (a := VB) (b := (N - 1) * n) (by vr_val) (by vr_read)
  mstep bumpCell_spec (mult := 4) (a := WB) (b := top) (by vr_val) (by vr_read tC)
  mlast addConstCell_spec (a := WB + 4 * top) (k := 6) (by vr_read)
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val,
    by vr_val, by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

@[expose] public def smSetC37 : Stmt :=
  .seq (copyWordCell 181 45)
  (.seq (copyWordCell 181 84)
  (.seq (copyWordCell 181 110)
  (.seq (copyWordCell 179 46)
  (.seq (copyWordCell 179 93)
  (.seq (bumpCell 50 dir74Delta dir74Delta 1)
  (.seq (copyWordCell 50 92)
  (.seq (copyWordCell dir74N 51)
  (.seq (copyWordCell dir74N 68)
  (.seq (copyWordCell dir74N 88)
  (.seq (storeConstCell 0 52)
  (.seq (storeConstCell 0 98)
  (.seq (copyWordCell 44 67)
  (.seq (copyWordCell 44 80)
  (.seq (copyWordCell 43 79)
  (.seq (copyWordCell 66 81)
  (.seq (copyWordCell 48 91)
  (.seq (addConstCell 126 dir74N 2)
  (.seq (mulCells 111 126 126) (bumpCell 114 dir74Clog dir74Clog 5)))))))))))))))))))

public theorem smSetC37_spec {w n ℓ D top RP NR N TR R0 : ℕ} {m : Mem w} (hw : 256 ≤ 2 ^ w)
    (nC : Holds m 193 n) (lC : Holds m 194 ℓ) (dC : Holds m 196 D) (tC : Holds m 181 top)
    (rC : Holds m 179 RP) (c44 : Holds m 44 NR) (c43 : Holds m 43 N) (c66 : Holds m 66 TR)
    (c48 : Holds m 48 R0) :
    MemSpec smSetC37 m fun c m' ↦
      Holds m' 45 top ∧ Holds m' 84 top ∧ Holds m' 110 top ∧ Holds m' 46 RP ∧ Holds m' 93 RP ∧
      Holds m' 50 (2 * D) ∧ Holds m' 92 (2 * D) ∧ Holds m' 51 n ∧ Holds m' 68 n ∧
      Holds m' 88 n ∧ Holds m' 52 0 ∧ Holds m' 98 0 ∧ Holds m' 67 NR ∧ Holds m' 80 NR ∧
      Holds m' 79 N ∧ Holds m' 81 TR ∧ Holds m' 91 R0 ∧ Holds m' 111 ((n + 2) * (n + 2)) ∧
      Holds m' 114 (6 * ℓ) ∧
      FrameOn (fun x ↦ x = 45 ∨ x = 46 ∨ x = 50 ∨ x = 51 ∨ x = 52 ∨ x = 67 ∨ x = 68 ∨ x = 79 ∨
        x = 80 ∨ x = 81 ∨ x = 84 ∨ x = 88 ∨ x = 91 ∨ x = 92 ∨ x = 93 ∨ x = 98 ∨ x = 110 ∨
        x = 111 ∨ x = 114 ∨ x = 126) m m' ∧ c ≤ 200 := by
  have hN' : dir74N = 193 := rfl
  have hD' : dir74Delta = 196 := rfl
  have hL' : dir74Clog = 194 := rfl
  unfold smSetC37
  mstep copyWordCell_spec tC
  mstep copyWordCell_spec (by vr_read tC)
  mstep copyWordCell_spec (by vr_read tC)
  mstep copyWordCell_spec (by vr_read rC)
  mstep copyWordCell_spec (by vr_read rC)
  mstep bumpCell_spec (mult := 1) (a := D) (b := D) (by vr_read dC) (by vr_read dC)
  mstep copyWordCell_spec (by vr_read)
  mstep copyWordCell_spec (by vr_read nC)
  mstep copyWordCell_spec (by vr_read nC)
  mstep copyWordCell_spec (by vr_read nC)
  mstep storeConstCell_spec (k := 0) (dst := 52)
  mstep storeConstCell_spec (k := 0) (dst := 98)
  mstep copyWordCell_spec (by vr_read c44)
  mstep copyWordCell_spec (by vr_read c44)
  mstep copyWordCell_spec (by vr_read c43)
  mstep copyWordCell_spec (by vr_read c66)
  mstep copyWordCell_spec (by vr_read c48)
  mstep addConstCell_spec (a := n) (k := 2) (by vr_read nC)
  mstep mulCells_spec (a := n + 2) (b := n + 2) (by vr_read) (by vr_read)
  mlast bumpCell_spec (mult := 5) (a := ℓ) (b := ℓ) (by vr_read lC) (by vr_read lC)
  exact ⟨by vr_read tC, by vr_read tC, by vr_read tC, by vr_read rC, by vr_read rC, by vr_val,
    by vr_val, by vr_read nC, by vr_read nC, by vr_read nC, by vr_read, by vr_read,
    by vr_read c44, by vr_read c44, by vr_read c43, by vr_read c66, by vr_read c48, by vr_read,
    by vr_val, by vr_frame, by omega⟩

@[expose] public def smSetup37 : Stmt := .seq smSetA37 (.seq smSetB37 smSetC37)

public theorem smSetup37_spec {w n ℓ D SBs P X RP top k lo b ps SRC DB R0 N SB TR NR WB WS VB
    OUT : ℕ} {m : Mem w} (hw : 256 ≤ 2 ^ w) (hb : 1 ≤ b)
    (hSRC : SRC = SBs + 3 * (n + 1) + ps + 16) (hDB : DB = SBs + 44 * (n + 1) + 16)
    (hR0 : R0 = DB + lo * n) (hN : N = 2 * b - 1) (hSB : SB = X + n * n + 16)
    (hTR : TR = SB + 2 * b) (hNR : NR = TR + 4 * N) (hWB : WB = NR + 8 * N)
    (hWS : WS = 10 * n + 6) (hVB : VB = WB + N * WS) (hOUT : OUT = VB + N * n)
    (nC : Holds m 193 n) (lC : Holds m 194 ℓ) (dC : Holds m 196 D) (sC : Holds m 227 SBs)
    (pC : Holds m 180 P) (xC : Holds m 178 X) (rC : Holds m 179 RP) (tC : Holds m 181 top)
    (kC : Holds m (SBs + 8 * (n + 1) + P + 16) k)
    (loC : Holds m (SBs + 13 * (n + 1) + P + 16) lo)
    (bC : Holds m (SBs + 14 * (n + 1) + P + 16) b)
    (psC : Holds m (SBs + 7 * (n + 1) + P + 16) ps)
    (sLo : 256 ≤ SBs) (sHi : SBs + 16 * (n + 1) + P + 16 < 2 ^ w) :
    MemSpec smSetup37 m fun c m' ↦
      SmCells37 m' 40 k SRC OUT N NR top RP (WB + (N - 1) * WS + 4 * top + 6) R0
        (VB + (N - 1) * n) (2 * D) n TR n VB SB lo (lo + b) WB WS DB ((n + 2) * (n + 2))
        (6 * ℓ) n ∧
      Holds m' 54 k ∧ Holds m' 55 OUT ∧ FrameOn (fun x ↦ 40 ≤ x ∧ x < 128) m m' ∧ c ≤ 800 := by
  subst hSRC hDB hR0
  unfold smSetup37
  refine MemSpec.bind (smSetA37_spec nC sC pC kC loC bC psC sLo sHi) ?_
  rintro c1 m1 ⟨a40, a54, a77, a122, a41, a78, a89, a48, fA, cA⟩
  refine MemSpec.bind (smSetB37_spec hw hb hN hSB hTR hNR hWB hWS hVB hOUT
    (nC.frameOn fA (by omega) (by omega)) (xC.frameOn fA (by omega) (by omega)) a122
    (tC.frameOn fA (by omega) (by omega))) ?_
  rintro c2 m2 ⟨b43, b76, b66, b44, b82, b83, b69, b42, b55, b47, b49, b90, fB, cB⟩
  have hi : ∀ x v, 128 ≤ x → x < 2 ^ w → Holds m x v → Holds m2 x v := fun x v h1 h2 hv ↦
    (hv.frameOn fA h2 (by omega)).frameOn fB h2 (by omega)
  refine MemSpec.mono (smSetC37_spec hw (hi _ _ (by omega) (by omega) nC)
    (hi _ _ (by omega) (by omega) lC) (hi _ _ (by omega) (by omega) dC)
    (hi _ _ (by omega) (by omega) tC) (hi _ _ (by omega) (by omega) rC)
    b44 b43 b66 (a48.frameOn fB (by omega) (by omega))) ?_
  rintro c3 m3 ⟨c45, c84, c110, c46, c93, c50, c92, c51, c68, c88, c52, c98, c67, c80, c79, c81,
    c91, c111, c114, fC, cC⟩
  have rA : ∀ x v, x < 2 ^ w → x ≠ 42 → x ≠ 43 → x ≠ 44 → x ≠ 47 → x ≠ 49 → x ≠ 55 →
      x ≠ 66 → x ≠ 69 → x ≠ 76 → x ≠ 82 → x ≠ 83 → x ≠ 90 → x ≠ 124 → x ≠ 125 → x ≠ 45 →
      x ≠ 46 → x ≠ 50 → x ≠ 51 → x ≠ 52 → x ≠ 67 → x ≠ 68 → x ≠ 79 → x ≠ 80 → x ≠ 81 →
      x ≠ 84 → x ≠ 88 → x ≠ 91 → x ≠ 92 → x ≠ 93 → x ≠ 98 → x ≠ 110 → x ≠ 111 → x ≠ 114 →
      x ≠ 126 → Holds m1 x v → Holds m3 x v := by
    intro x v hx h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
      h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 hv
    exact (hv.frameOn fB hx (by omega)).frameOn fC hx (by omega)
  have rB : ∀ x v, x < 2 ^ w → x ≠ 45 → x ≠ 46 → x ≠ 50 → x ≠ 51 → x ≠ 52 → x ≠ 67 → x ≠ 68 →
      x ≠ 79 → x ≠ 80 → x ≠ 81 → x ≠ 84 → x ≠ 88 → x ≠ 91 → x ≠ 92 → x ≠ 93 → x ≠ 98 →
      x ≠ 110 → x ≠ 111 → x ≠ 114 → x ≠ 126 → Holds m2 x v → Holds m3 x v := by
    intro x v hx h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 hv
    exact hv.frameOn fC hx (by omega)
  have A : ∀ x v, x < 2 ^ w → (x = 40 ∨ x = 41 ∨ x = 48 ∨ x = 54 ∨ x = 77 ∨ x = 78 ∨ x = 89) →
      Holds m1 x v → Holds m3 x v := fun x v hx hs hv ↦
    rA x v hx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hv
  have B : ∀ x v, x < 2 ^ w → (x = 42 ∨ x = 43 ∨ x = 44 ∨ x = 47 ∨ x = 49 ∨ x = 55 ∨ x = 66 ∨
      x = 69 ∨ x = 76 ∨ x = 82 ∨ x = 83 ∨ x = 90) → Holds m2 x v → Holds m3 x v :=
    fun x v hx hs hv ↦
    rB x v hx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hv
  refine ⟨⟨A _ _ (by omega) (by omega) a40, A _ _ (by omega) (by omega) a41,
    B _ _ (by omega) (by omega) b42, B _ _ (by omega) (by omega) b43,
    B _ _ (by omega) (by omega) b44, c45, c46, B _ _ (by omega) (by omega) b47,
    A _ _ (by omega) (by omega) a48, B _ _ (by omega) (by omega) b49, c50, c51, c52,
    B _ _ (by omega) (by omega) b66, c67, c68, B _ _ (by omega) (by omega) b69,
    B _ _ (by omega) (by omega) b76, A _ _ (by omega) (by omega) a77,
    A _ _ (by omega) (by omega) a78, c79, c80, c81, B _ _ (by omega) (by omega) b82,
    B _ _ (by omega) (by omega) b83, c84, c88, A _ _ (by omega) (by omega) a89,
    B _ _ (by omega) (by omega) b90, c91, c92, c93, c98, c110, c111, c114⟩,
    A _ _ (by omega) (by omega) a54, B _ _ (by omega) (by omega) b55, ?_, by omega⟩
  exact (fA.mono fun x hx ↦ by omega).trans ((fB.mono fun x hx ↦ by omega).trans
    (fC.mono fun x hx ↦ by omega))

@[expose] public def smPre37 : Stmt :=
  .seq (copyWordCell 180 160)
  (.seq (copyWordCell 177 161)
  (.seq scProgram
  (.seq (copyWordCell 169 181)
  (.seq (copyWordCell 180 128) (copyWordCell 178 129)))))

public theorem smPre37_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count) (i0 : Fin L.B)
    (hi0 : (i0 : ℕ) = L.pieceBdStart p)
    (c180 : Holds m 180 p) (c177 : Holds m 177 (segBase n 27))
    (c178 : Holds m 178 (segBase n 27 + 9 * (n + 1))) :
    MemSpec smPre37 m fun c m' ↦ ∃ top : ℕ, ∃ rep : Fin top → Fin n,
      Holds m' 181 top ∧ (∀ c : Fin top, Holds m' (segBase n 27 + 8 * n + 9 + c) (rep c)) ∧
      L.RepCover ctx.graph ctx.Δ p i0 (univ.image rep) ∧
      top = ((smOutside37 L p).image (projKey L ctx.graph ctx.Δ i0 (L.pieceBd p))).card ∧
      Holds m' 128 p ∧ Holds m' 129 (segBase n 27 + 9 * (n + 1)) ∧
      Static74 m' ctx L ∧ FrameOn (smWp n) m m' ∧
      c ≤ 2000 * (L.pieceBdCount p * ((n + 1) * (Nat.clog 2 (n + 2) + 1))) + 2020 := by
  have hv := h.valid
  have pn : (p : ℕ) < n := lt_of_lt_of_le p.isLt hv.count_le
  have fit := segments_fit n
  have q2 := quadratic_le_seg n
  have low := low_le_seg n
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have big : 9 * (n + 1) + 1 ≤ seg n := by nlinarith
  unfold smPre37
  refine MemSpec.bind (sm_copy c180 (by omega) (by omega)) ?_
  rintro k1 m1 ⟨rfl, d160, f1⟩
  refine MemSpec.bind (sm_copy (c177.frameOn f1 (by omega) (by omega)) (by omega) (by omega)) ?_
  rintro k2 m2 ⟨rfl, d161, f2⟩
  have F2 : FrameOn (smWp n) m m2 :=
    (f1.mono fun x hx ↦ by unfold smWp; omega).trans (f2.mono fun x hx ↦ by unfold smWp; omega)
  have h2 : Static74 m2 ctx L := sm_static h F2 fun x hx ↦ smWp_sub (Or.inl hx)
  refine MemSpec.bind (scProgram_spec_root37 h2 p i0 hi0 le_rfl (by omega)
    (d160.frameOn f2 (by omega) (by omega)) d161) ?_
  rintro k3 m3 ⟨top, rep, h169, hrep, cover, -, htop, f3, cost3⟩
  have F3 : FrameOn (smWp n) m m3 := F2.trans (f3.mono fun x hx ↦ by unfold smWp; omega)
  have topN : top ≤ n := htop ▸ canonical_le_n L _ _ _ p
  refine MemSpec.bind (sm_copy h169 (by omega) (by omega)) ?_
  rintro k4 m4 ⟨rfl, d181, f4⟩
  have F4 : FrameOn (smWp n) m m4 := F3.trans (f4.mono fun x hx ↦ by unfold smWp; omega)
  refine MemSpec.bind (sm_copy (c180.frameOn F4 (by omega) (by unfold smWp; omega))
    (by omega) (by omega)) ?_
  rintro k5 m5 ⟨rfl, d128, f5⟩
  have F5 : FrameOn (smWp n) m m5 := F4.trans (f5.mono fun x hx ↦ by unfold smWp; omega)
  refine MemSpec.mono (sm_copy (c178.frameOn F5 (by omega) (by unfold smWp; omega))
    (by omega) (by omega)) ?_
  rintro k6 m6 ⟨rfl, d129, f6⟩
  have F6 : FrameOn (smWp n) m m6 := F5.trans (f6.mono fun x hx ↦ by unfold smWp; omega)
  refine ⟨top, rep, (d181.frameOn f5 (by omega) (by omega)).frameOn f6 (by omega) (by omega),
    fun c ↦ ?_, cover, htop, d128.frameOn f6 (by omega) (by omega), d129,
    sm_static h F6 fun x hx ↦ smWp_sub (Or.inl hx), F6, by omega⟩
  have cl : (c : ℕ) < n := lt_of_lt_of_le c.isLt topN
  exact (((hrep c).frameOn f4 (by omega) (by omega)).frameOn f5 (by omega) (by omega)).frameOn f6
    (by omega) (by omega)

public theorem smPiece37_inside_entry {n : ℕ} {point : UDG.Spec.Input n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m (main37Ctx point L) L) (p : Fin L.count)
    (hs : Small35 L (p37Delta n) p)
    (c180 : Holds m 180 p) (c177 : Holds m 177 (segBase n 27))
    (c178 : Holds m 178 (segBase n 27 + 9 * (n + 1))) :
    MemSpec smPre37 m fun _ m' ↦ InsideEntryAt37 point m' L p := by
  have hlt := pieceBdStart_lt_of_static h p
  exact MemSpec.mono (smPre37_spec h p ⟨L.pieceBdStart p, hlt⟩ rfl c180 c177 c178)
    fun _ _ ⟨_, _, _, _, _, _, c128, c129, st, _⟩ ↦ ⟨st, hs, c128, c129⟩

section Sem

variable {n : ℕ} (L : StaticData74 n)

@[expose] public def smSrc37 (p : Fin L.count) (d : Fin n) (j : ℕ) : Fin n :=
  if h : j < (L.piece p).card then siMember L p h else d

public theorem smSrc37_lt {p : Fin L.count} {d : Fin n} {j : ℕ} (h : j < (L.piece p).card) :
    smSrc37 L p d j = siMember L p h := by
  simp [smSrc37, h]

public theorem smSrc37_image {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ)
    (p : Fin L.count) (d : Fin n) :
    (range (L.piece p).card).image (smSrc37 L p d) = L.piece p := by
  have fit := L.pieceStart_add_card_le p
  ext v
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [smSrc37_lt L hj]
    exact si_mem_piece hv hj (by omega)
  · intro hvP
    obtain ⟨a, ha, hak, rfl⟩ := si_exists_pos hv hvP
    exact ⟨a, hak, by rw [smSrc37_lt L hak]; rfl⟩

public theorem viaBd_le_cap37 (G : SimpleGraph (Fin n)) (p : Fin L.count) (c : ℕ) (s t : Fin n) :
    L.viaBd G p c s t ≤ c := by
  unfold StaticData74.viaBd
  exact (Finset.fold_min_le _).mpr (Or.inl le_rfl)

public theorem outVal37_le_cap {G : SimpleGraph (Fin n)} (p : Fin L.count) (c top : ℕ)
    (rep : ℕ → Fin n) (s : Fin n) : outVal37 L (G := G) p c top rep s ≤ c := by
  unfold outVal37
  exact Finset.sup_le fun r _ ↦ viaBd_le_cap37 L G p c s r

public theorem bdMinKey_le37 {G : SimpleGraph (Fin n)} (hc : G.Connected) (Δ : ℕ) (i0 : Fin L.B)
    (s : Fin n) (A : Finset (Fin L.B)) (t : Fin n) :
    bdMinKey L G Δ i0 s A t ≤ 2 * n + 2 * Δ := by
  unfold bdMinKey
  split
  · rename_i hA
    obtain ⟨i, hi⟩ := hA
    refine (Finset.inf'_le _ hi).trans ?_
    unfold StaticData74.classKey
    have := StaticData74.dist_lt_of_connected hc (L.bdAt i) s
    have := StaticData74.dist_lt_of_connected hc (L.bdAt i) t
    omega
  · omega

public theorem smallEcc_empty37 (G : SimpleGraph (Fin n)) (p : Fin L.count) (c : ℕ) (s : Fin n) :
    L.smallEcc G p c (univ.image (Fin.elim0 : Fin 0 → Fin n)) s =
      (L.piece p).sup fun t ↦ min (L.inDist G p s t) (L.viaBd G p c s t) := by
  unfold StaticData74.smallEcc
  simp

public theorem smPiece37_value {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ)
    (G : SimpleGraph (Fin n)) (p : Fin L.count) (d : Fin n) (O : Fin n → ℕ)
    (sem : ∀ s, L.pieceOf s = p → StaticData74.ecc G s =
      max (O s) ((L.piece p).sup fun t ↦ min (L.inDist G p s t) (L.viaBd G p n s t))) :
    max (smPre37Max (fun j ↦ O (smSrc37 L p d j)) (L.piece p).card)
        ((L.piece p).sup (L.smallEcc G p n (univ.image (Fin.elim0 : Fin 0 → Fin n)))) =
      L.pieceEccMax G p := by
  have e1 : smPre37Max (fun j ↦ O (smSrc37 L p d j)) (L.piece p).card = (L.piece p).sup O := by
    unfold smPre37Max
    rw [show (L.piece p).sup O = ((range (L.piece p).card).image (smSrc37 L p d)).sup O by
      rw [smSrc37_image L hv p d], Finset.sup_image]
    rfl
  have e2 : (L.piece p).sup (L.smallEcc G p n (univ.image (Fin.elim0 : Fin 0 → Fin n))) =
      (L.piece p).sup fun s ↦ (L.piece p).sup fun t ↦
        min (L.inDist G p s t) (L.viaBd G p n s t) := by
    exact Finset.sup_congr rfl fun s _ ↦ smallEcc_empty37 L G p n s
  rw [e1, e2]
  unfold StaticData74.pieceEccMax
  rw [Finset.sup_congr rfl fun s hs ↦ sem s (L.mem_piece.mp hs)]
  exact (Finset.sup_sup (f := O) (g := fun s ↦ (L.piece p).sup fun t ↦
    min (L.inDist G p s t) (L.viaBd G p n s t))).symm

end Sem

@[expose] public def cSm37 : ℕ := 22000

public theorem smPiece37_cost_arith {k b n ℓ π S c1 c2 c4 c5 c8 : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b)
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (h1 : c1 ≤ 2000 * (b * ((n + 1) * (ℓ + 1))) + 2020)
    (h2 : c2 ≤ 129 * k ^ 3 + 103 * k ^ 2 + 68 * k + 109)
    (h4 : c4 ≤ smallPieceCost37 2700 k b n ℓ π S)
    (h5 : c5 ≤ 37 * k + 1000)
    (h8 : c8 ≤ (62 * b + 87) * (0 + k) * k + 65 * k + 250) :
    c1 + c2 + c4 + c5 + c8 ≤ smallPieceCost37 cSm37 k b n ℓ π S := by
  have split : smallPieceCost37 cSm37 k b n ℓ π S =
      smallPieceCost37 2700 k b n ℓ π S + smallPieceCost37 19300 k b n ℓ π S := by
    unfold smallPieceCost37 cSm37; ring
  rw [split]
  have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hk
  have kk3 : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have k23 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have bnl : 1 ≤ b * n * ℓ := Nat.mul_le_mul (Nat.mul_le_mul hb hn) hℓ
  have e1 : b * ((n + 1) * (ℓ + 1)) = b * n * ℓ + b * n + b * ℓ + b := by ring
  have b1 : b * n ≤ b * n * ℓ := Nat.le_mul_of_pos_right _ hℓ
  have b2 : b * ℓ ≤ b * n * ℓ := by
    have := Nat.mul_le_mul_right ℓ (Nat.le_mul_of_pos_right b hn)
    simpa [Nat.mul_assoc] using this
  have b3 : b ≤ b * n * ℓ := le_trans (Nat.le_mul_of_pos_right _ hn) b1
  have e8 : (62 * b + 87) * (0 + k) * k = 62 * (k * b * k) + 87 * (k * k) := by ring
  have kbk : k * k ≤ k * b * k := by
    have := Nat.mul_le_mul_right k (Nat.le_mul_of_pos_right k hb)
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this
  have kk : k * k = k ^ 2 := (pow_two k).symm
  have rest : 0 ≤ 19300 * k * (S + π) := Nat.zero_le _
  have e19 : smallPieceCost37 19300 k b n ℓ π S =
      19300 * k ^ 3 + 19300 * (b * n * ℓ) + 19300 * (k * b * k) + 19300 * k * (S + π) := by
    unfold smallPieceCost37; ring
  rw [e19]
  rw [e1] at h1
  rw [e8] at h8
  omega

public theorem smLay37 {w s n B lo b k ps top N SRC DB R0 SB TR NR WB WS VB OUT SBs W ℓ : ℕ}
    (hw : 256 * s ≤ 2 ^ w) (hs : 24 * (n * n) + 64 * n + 128 ≤ s) (hSBs : SBs = 3 * s)
    (hW : W = 27 * s) (hB : B ≤ n) (hlob : lo + b ≤ B) (hb : 1 ≤ b)
    (hps : ps + k ≤ n) (htop : top ≤ n) (htop0 : 0 < top)
    (hSRC : SRC = SBs + 3 * (n + 1) + ps + 16) (hDB : DB = SBs + 44 * (n + 1) + 16)
    (hR0 : R0 = DB + lo * n) (hNt : N = t37N lo (lo + b))
    (hSB : SB = W + 9 * (n + 1) + n * n + 16)
    (hTR : TR = SB + 2 * b) (hNR : NR = TR + 4 * N) (hWB : WB = NR + 8 * N)
    (hWS : WS = 10 * n + 6) (hVB : VB = WB + N * WS) (hOUT : OUT = VB + N * n)
    (hBn : B * n ≤ n * n) (hlon : lo * n + n ≤ n * n) (hNWS : N * WS ≤ 20 * (n * n) + 12 * n)
    (hNn : N * n ≤ 2 * (n * n)) (hR : 6 * ℓ ≤ w)
    (room : (n + 2) * (n + 2) * ((n + 2) * (n + 2)) * top ≤ 2 ^ (6 * ℓ))
    (topU : top ≤ (n + 2) * (n + 2)) :
    DrvLay37 w (40 + 39) N top ((n + 2) * (n + 2)) (6 * ℓ) WS WB NR TR DB R0 (W + 8 * n + 9) n B ∧
    TreeLay37 w (40 + 16) SB TR NR lo (lo + b) ∧
    SmLay37 w 40 k SRC OUT top (W + 8 * n + 9) R0 DB B SB VB n WB WS N n ∧
    OUT + k < 28 * s ∧ 121 ≤ OUT := by
  have hN : N = 2 * b - 1 := by rw [hNt]; unfold t37N; omega
  subst hSBs hW hSRC hDB hR0 hSB hTR hNR hWB hVB hOUT
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, htop0, topU, hR, room⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, htop, by omega, by omega⟩,
    by omega, by omega⟩

@[expose] public def smMid37 : Stmt := .seq smSetup37 (smOutEval37 40)

@[expose] public def smTail37 : Stmt :=
  .seq smMax37
  (.seq (smAnsUpd37 120 118)
  (.seq (copyWordCell 180 151)
  (.seq (copyWordCell 178 152)
  (.seq (copyWordCell 179 153)
  (.seq (storeConstCell 0 154)
  (.seq smallCross74 (smAnsUpd37 156 155)))))))

@[expose] public def smPost37 : Stmt := .seq smMid37 smTail37

@[expose] public def smPiece37 : Stmt := .seq smPre37 (.seq smallInside74 smPost37)

set_option maxHeartbeats 400000 in

public theorem smMid37_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count) (i0 : Fin L.B)
    (hi0 : (i0 : ℕ) = L.pieceBdStart p) (hsq : ctx.Δ ^ 2 ≤ n) {top : ℕ} (rep : Fin top → Fin n)
    (topPos : 0 < top)
    (repC : ∀ c : Fin top, Holds m (segBase n 27 + 8 * n + 9 + c) (rep c))
    (hcov : L.RepCover ctx.graph ctx.Δ p i0 (univ.image rep))
    (htop : top = ((smOutside37 L p).image (projKey L ctx.graph ctx.Δ i0 (L.pieceBd p))).card)
    (c180 : Holds m 180 p) (c178 : Holds m 178 (segBase n 27 + 9 * (n + 1)))
    (c179 : Holds m 179 (segBase n 27 + 8 * n + 9)) (c181 : Holds m 181 top) :
    MemSpec smMid37 m fun c m' ↦ ∃ OUT : ℕ, 121 ≤ OUT ∧
      OUT + (L.piece p).card < segBase n 28 ∧
      Holds m' 54 (L.piece p).card ∧ Holds m' 55 OUT ∧
      (∀ j, j < (L.piece p).card → Holds m' (OUT + j)
        (outVal37 L (G := ctx.graph) p n top (repNat37 rep (L.bdAt i0))
          (smSrc37 L p (L.bdAt i0) j))) ∧
      FrameOn (fun x ↦ (40 ≤ x ∧ x < 146) ∨
        (segBase n 27 + 9 * (n + 1) + n * n + 16 ≤ x ∧ x < segBase n 28)) m m' ∧
      c ≤ 800 + smallPieceCost37 2700 (L.piece p).card (L.pieceBd p).card n (Nat.clog 2 (n + 2))
        ((smOutside37 L p).image (projKey L ctx.graph ctx.Δ i0 (L.pieceBd p))).card
        (treeClassSum L ctx.graph ctx.Δ i0 (smOutside37 L p)
          (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p)) := by
  have hv := h.valid
  obtain ⟨hc, -, -⟩ := h.small_hyps
  have pn : (p : ℕ) < n := lt_of_lt_of_le p.isLt hv.count_le
  have fit := segments_fit n
  have q2 := quadratic_le_seg n
  obtain ⟨-, -, bS, -, -⟩ := static74_bases n
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have hD : stD n = 16 + 44 * (n + 1) := rfl
  have hb1 : 1 ≤ L.pieceBdCount p := by
    rw [L.pieceBdCount_eq]
    exact Finset.card_pos.mpr (L.pieceBd_nonempty hv.rep_bd hv.rep_mem p)
  have hbB := sc_bd_le L p
  have hBn := hv.B_le
  have kn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hk1 : 1 ≤ (L.piece p).card :=
    Finset.card_pos.mpr ⟨L.rep p, L.mem_piece.mpr (hv.rep_mem p)⟩
  have psk := L.pieceStart_add_card_le p
  have Δn : ctx.Δ ≤ n := (Nat.le_self_pow (by norm_num) _).trans hsq
  have hw : 256 ≤ 2 ^ wordWidth 96 n := by have := low_le_seg n; omega
  have Bn : L.B * n ≤ n * n := Nat.mul_le_mul_right n hBn
  have lon : L.pieceBdStart p * n + n ≤ n * n := by
    have := Nat.mul_le_mul_right n (show L.pieceBdStart p + 1 ≤ n by omega)
    rw [add_mul, one_mul] at this
    exact this
  have bigs : 24 * (n * n) + 64 * n + 128 ≤ seg n := by nlinarith
  have hww := wordWidth96_eq n
  have topN : top ≤ n := htop ▸ canonical_le_n L _ _ _ p
  have hU : 4 * ctx.Δ < (n + 2) * (n + 2) := by nlinarith
  have hP : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have room : (n + 2) * (n + 2) * ((n + 2) * (n + 2)) * top ≤ 2 ^ (6 * Nat.clog 2 (n + 2)) := by
    obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ Nat.clog 2 (n + 2) := ⟨_, rfl⟩
    have e : 2 ^ (6 * Nat.clog 2 (n + 2)) = X * X * (X * X) * (X * X) := by
      rw [hX, mul_comm 6, pow_mul]; ring
    rw [e]
    rw [← hX] at hP
    have h1 : (n + 2) * (n + 2) * ((n + 2) * (n + 2)) ≤ X * X * (X * X) :=
      Nat.mul_le_mul (Nat.mul_le_mul hP hP) (Nat.mul_le_mul hP hP)
    have h2 : top ≤ X * X := le_trans (by omega) (Nat.le_mul_self X)
    exact Nat.mul_le_mul h1 h2
  have topU : top ≤ (n + 2) * (n + 2) := le_trans (by omega) (Nat.le_mul_self (n + 2))

  obtain ⟨N, hN0⟩ : ∃ N, N = t37N (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p) :=
    ⟨_, rfl⟩
  have hN : N = 2 * L.pieceBdCount p - 1 := by rw [hN0]; unfold t37N; omega
  obtain ⟨SRC, hSRC⟩ : ∃ x, x = regionBase n .staticData + 3 * (n + 1) + L.pieceStart p + 16 :=
    ⟨_, rfl⟩
  obtain ⟨DB, hDB⟩ : ∃ x, x = regionBase n .staticData + 44 * (n + 1) + 16 := ⟨_, rfl⟩
  obtain ⟨R0, hR0⟩ : ∃ x, x = DB + L.pieceBdStart p * n := ⟨_, rfl⟩
  obtain ⟨SB, hSB⟩ : ∃ x, x = segBase n 27 + 9 * (n + 1) + n * n + 16 := ⟨_, rfl⟩
  obtain ⟨TR, hTR⟩ : ∃ x, x = SB + 2 * L.pieceBdCount p := ⟨_, rfl⟩
  obtain ⟨NR, hNR⟩ : ∃ x, x = TR + 4 * N := ⟨_, rfl⟩
  obtain ⟨WB, hWB⟩ : ∃ x, x = NR + 8 * N := ⟨_, rfl⟩
  obtain ⟨WS, hWS⟩ : ∃ x, x = 10 * n + 6 := ⟨_, rfl⟩
  obtain ⟨VB, hVB⟩ : ∃ x, x = WB + N * WS := ⟨_, rfl⟩
  obtain ⟨OUT, hOUT⟩ : ∃ x, x = VB + N * n := ⟨_, rfl⟩
  have hN2 : N ≤ 2 * n := by omega
  have hNWS : N * WS ≤ 20 * (n * n) + 12 * n := by
    rw [hWS]
    calc N * (10 * n + 6) ≤ (2 * n) * (10 * n + 6) := Nat.mul_le_mul_right _ hN2
      _ = 20 * (n * n) + 12 * n := by ring
  have hNn : N * n ≤ 2 * (n * n) := by
    calc N * n ≤ (2 * n) * n := Nat.mul_le_mul_right _ hN2
      _ = 2 * (n * n) := by ring
  obtain ⟨lay, tlay, slay, outHi, outLo⟩ := smLay37 (w := wordWidth 96 n) (s := seg n)
    (B := L.B) (lo := L.pieceBdStart p) (b := L.pieceBdCount p) (k := (L.piece p).card)
    (ps := L.pieceStart p) (top := top) (SBs := regionBase n .staticData) (W := segBase n 27)
    (ℓ := Nat.clog 2 (n + 2)) (by omega) bigs bS s27 hBn hbB hb1 psk topN topPos hSRC hDB hR0
    hN0 hSB hTR hNR hWB hWS hVB hOUT Bn lon hNWS hNn (by rw [hww]; omega) room topU
  obtain ⟨dN, dL, -, dD, dR⟩ := h.dirs.dir
  obtain ⟨sz, st, bc, bs⟩ := smallCross74_cells h p
  unfold smMid37

  refine MemSpec.bind (smSetup37_spec (ℓ := Nat.clog 2 (n + 2)) (D := ctx.Δ)
    (SBs := regionBase n .staticData) (P := p) (X := segBase n 27 + 9 * (n + 1))
    (RP := segBase n 27 + 8 * n + 9) (top := top) hw hb1 hSRC hDB hR0 hN
    hSB hTR hNR hWB hWS hVB hOUT dN dL dD (dR .staticData) c180 c178 c179 c181
    sz bs bc st (by omega) (by omega)) ?_
  rintro c3 m3 ⟨cells, c54, c55, f3, cost3⟩
  have h3 : Static74 m3 ctx L := sm37_static h f3 fun x hx ↦ by unfold smW37; omega
  have repC3 : ∀ c : Fin top, Holds m3 (segBase n 27 + 8 * n + 9 + c) (rep c) := fun c ↦ by
    have cl : (c : ℕ) < n := lt_of_lt_of_le c.isLt topN
    exact (repC c).frameOn f3 (by omega) (by omega)
  have srcC : ∀ j, j < (L.piece p).card →
      Holds m3 (SRC + j) (smSrc37 L p (L.bdAt i0) j : ℕ) := fun j hj ↦ by
    have hv3 := smallCross74_vc h3 p j hj
    rw [siVert_eq (by omega)] at hv3
    rw [smSrc37_lt L hj, show SRC + j = regionBase n .staticData + (16 + 3 * (n + 1)) +
      L.pieceStart p + j by omega]
    exact hv3
  have dC : ∀ (i : Fin L.B) (x : Fin n),
      Holds m3 (DB + i * n + x) (ctx.graph.dist (L.bdAt i) x) := fun i x ↦ by
    rw [show DB + (i : ℕ) * n + x = regionBase n .staticData + stD n + (i : ℕ) * n + x by
      omega]
    exact h3.dist i x
  have r0C : ∀ x : Fin n, Holds m3 (R0 + x) (ctx.graph.dist (L.bdAt i0) x) := fun x ↦ by
    rw [show R0 + (x : ℕ) = DB + (i0 : ℕ) * n + x by rw [hR0, hi0]]
    exact dC i0 x
  subst hN0

  refine MemSpec.mono (smOutEval37_classified (E := 40) (W := segBase n 27) (S := n) (cap := n)
    (U := (n + 2) * (n + 2)) (R := 6 * Nat.clog 2 (n + 2)) (src := smSrc37 L p (L.bdAt i0))
    h p i0 hi0 rep (L.bdAt i0) repC3 hcov htop hU hk1 le_rfl lay tlay slay cells
    (fun t _ ↦ by
      have := StaticData74.dist_lt_of_connected hc (L.bdAt i0) (repNat37 rep (L.bdAt i0) t)
      omega)
    (fun s v _ t _ ↦ by
      have := bdMinKey_le37 L hc ctx.Δ i0 s
        (blk37 L.B (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p) v)
        (repNat37 rep (L.bdAt i0) t)
      omega)
    (fun s t _ ↦ by
      have := StaticData74.dist_lt_of_connected hc (L.bdAt i0) (repNat37 rep (L.bdAt i0) t)
      have := bdMinKey_le37 L hc ctx.Δ i0 s (L.pieceBd p) (repNat37 rep (L.bdAt i0) t)
      omega)
    (by omega) (by omega) le_rfl srcC dC r0C) ?_
  rintro c4 m4 ⟨outs, f4, cost4⟩
  refine ⟨OUT, outLo, by omega,
    c54.frameOn f4 (by omega) (by unfold tree37W drvW37 srcW37; omega),
    c55.frameOn f4 (by omega) (by unfold tree37W drvW37 srcW37; omega),
    fun j hj ↦ (outs j hj).1, ?_, by omega⟩
  exact (f3.mono fun x hx ↦ by omega).trans (f4.mono fun x hx ↦ by
    unfold tree37W drvW37 srcW37 at hx; omega)

set_option maxHeartbeats 400000 in

public theorem smTail37_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count) {OUT a : ℕ}
    {v : ℕ → ℕ} (oLo : 121 ≤ OUT) (oHi : OUT + (L.piece p).card < segBase n 28)
    (vle : ∀ j, j < (L.piece p).card → v j ≤ n)
    (cv : ∀ j, j < (L.piece p).card → Holds m (OUT + j) (v j))
    (c54 : Holds m 54 (L.piece p).card) (c55 : Holds m 55 OUT)
    (c180 : Holds m 180 p) (c178 : Holds m 178 (segBase n 27 + 9 * (n + 1)))
    (c179 : Holds m 179 (segBase n 27 + 8 * n + 9))
    (c208 : Holds m 208 a) (ha : a < 2 ^ wordWidth 96 n)
    (blk : ∀ a b (ha : a < (L.piece p).card) (hb : b < (L.piece p).card),
      Holds m (segBase n 27 + 9 * (n + 1) + a * (L.piece p).card + b)
        (L.inDist ctx.graph p (siMember L p ha) (siMember L p hb)))
    (hIP : (L.piece p).sup (L.smallEcc ctx.graph p n (univ.image (Fin.elim0 : Fin 0 → Fin n)))
      ≤ n) :
    MemSpec smTail37 m fun c m' ↦
      Holds m' 208 (max (max a (smPre37Max v (L.piece p).card))
        ((L.piece p).sup (L.smallEcc ctx.graph p n (univ.image (Fin.elim0 : Fin 0 → Fin n))))) ∧
      FrameOn (fun x ↦ (116 ≤ x ∧ x < 176) ∨ x = 208) m m' ∧
      c ≤ 37 * (L.piece p).card + 57 +
        ((62 * L.pieceBdCount p + 87) * (0 + (L.piece p).card) * (L.piece p).card +
          65 * (L.piece p).card + 250) := by
  have fit := segments_fit n
  have q2 := quadratic_le_seg n
  have low := low_le_seg n
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have kn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have kk : (L.piece p).card * (L.piece p).card ≤ n * n := Nat.mul_le_mul kn kn
  have big : 9 * (n + 1) + n * n + 1 ≤ seg n := by nlinarith
  have hw : 256 ≤ 2 ^ wordWidth 96 n := by omega
  have MOle := smPre37Max_le vle
  unfold smTail37
  refine MemSpec.bind (smMax37_spec (V := n) hw (by omega) vle oLo (by omega) c54 c55 cv) ?_
  rintro c5 m5 ⟨h118, f5, cost5⟩
  refine MemSpec.bind (smAnsUpd37_spec (e := 120) (src := 118) hw (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ha (by omega) (c208.frameOn f5 (by omega) (by omega)) h118) ?_
  rintro c6 m6 ⟨h208a, f6, cost6⟩
  have F6 : FrameOn (fun x ↦ (116 ≤ x ∧ x < 176) ∨ x = 208) m m6 :=
    (f5.mono fun x hx ↦ by omega).trans (f6.mono fun x hx ↦ by omega)
  refine MemSpec.bind (sm_copy (c180.frameOn F6 (by omega) (by omega)) (by omega) (by omega)) ?_
  rintro k7 m7 ⟨rfl, d151, f7⟩
  refine MemSpec.bind (sm_copy ((c178.frameOn F6 (by omega) (by omega)).frameOn
    f7 (by omega) (by omega)) (by omega) (by omega)) ?_
  rintro k8 m8 ⟨rfl, d152, f8⟩
  refine MemSpec.bind (sm_copy (((c179.frameOn F6 (by omega) (by omega)).frameOn f7 (by omega)
    (by omega)).frameOn f8 (by omega) (by omega)) (by omega) (by omega)) ?_
  rintro k9 m9 ⟨rfl, d153, f9⟩
  refine MemSpec.bind (storeConstCell_spec (k := 0) (dst := 154) (by omega) (by omega)) ?_
  rintro k10 m10 ⟨rfl, rfl⟩
  have f10 : FrameOn (fun x ↦ x = 154) m9
      (cellUpdate m9 154 (.word (BitVec.ofNat (wordWidth 96 n) 0))) :=
    (FrameOn.refl _ m9).update (by omega) rfl
  have F10 : FrameOn (fun x ↦ (116 ≤ x ∧ x < 176) ∨ x = 208) m
      (cellUpdate m9 154 (.word (BitVec.ofNat (wordWidth 96 n) 0))) :=
    F6.trans ((f7.mono fun x hx ↦ by omega).trans ((f8.mono fun x hx ↦ by omega).trans
      ((f9.mono fun x hx ↦ by omega).trans (f10.mono fun x hx ↦ by omega))))
  have h10 := sm37_static h F10 fun x hx ↦ by unfold smW37 smW; omega
  have blk' : ∀ a b (ha : a < (L.piece p).card) (hb : b < (L.piece p).card),
      Holds (cellUpdate m9 154 (.word (BitVec.ofNat (wordWidth 96 n) 0)))
        (segBase n 27 + 9 * (n + 1) + a * (L.piece p).card + b)
        (L.inDist ctx.graph p (siMember L p ha) (siMember L p hb)) := by
    intro a' b' ha' hb'
    have r := cc_row_lt ha' hb'
    exact (blk a' b' ha' hb').frameOn F10 (by omega) (by omega)
  refine MemSpec.bind (smallCross74_spec (r := 0) (rep := (Fin.elim0 : Fin 0 → Fin n))
    (X := segBase n 27 + 9 * (n + 1)) (Rb := segBase n 27 + 8 * n + 9) h10
    (((d151.frameOn f8 (by omega) (by omega)).frameOn f9 (by omega) (by omega)).frameOn f10
      (by omega) (by omega))
    ((d152.frameOn f9 (by omega) (by omega)).frameOn f10 (by omega) (by omega))
    (d153.frameOn f10 (by omega) (by omega)) (cellUpdate_same _ _ _) blk'
    (fun j ↦ j.elim0) (by omega) (by omega) (by omega) (by omega)) ?_
  rintro c11 m11 ⟨h155, f11, cost11⟩
  have h208b : Holds m11 208 (max a (smPre37Max v (L.piece p).card)) :=
    (((((h208a.frameOn f7 (by omega) (by omega)).frameOn f8 (by omega) (by omega)).frameOn f9
      (by omega) (by omega)).frameOn f10 (by omega) (by omega)).frameOn f11 (by omega)
      (by omega))
  refine MemSpec.mono (smAnsUpd37_spec (e := 156) (src := 155) hw (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (max_lt ha (by omega)) (by omega) h208b h155) ?_
  rintro c12 m12 ⟨hfin, f12, cost12⟩
  exact ⟨hfin, F10.trans ((f11.mono fun x hx ↦ by omega).trans (f12.mono fun x hx ↦ by omega)),
    by omega⟩

set_option maxHeartbeats 400000 in

public theorem smPiece37_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count)
    (hs : Small35 L ctx.Δ p) (hsq : ctx.Δ ^ 2 ≤ n) {a : ℕ}
    (c180 : Holds m 180 p) (c177 : Holds m 177 (segBase n 27))
    (c178 : Holds m 178 (segBase n 27 + 9 * (n + 1)))
    (c179 : Holds m 179 (segBase n 27 + 8 * n + 9))
    (c208 : Holds m 208 a) (ha : a < 2 ^ wordWidth 96 n) :
    MemSpec smPiece37 m fun c m' ↦
      Holds m' 208 (max a (L.pieceEccMax ctx.graph p)) ∧
      FrameOn (fun x ↦ smWp37 n x ∨ x = 208) m m' ∧
      c ≤ smPieceBound37 cSm37 ctx L p := by
  have hv := h.valid
  obtain ⟨hc, -, -⟩ := h.small_hyps
  have fit := segments_fit n
  have q2 := quadratic_le_seg n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have hlt := pieceBdStart_lt_of_static h p
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin L.B, (i0 : ℕ) = L.pieceBdStart p := ⟨⟨_, hlt⟩, rfl⟩
  have hb1 : 1 ≤ L.pieceBdCount p := by
    rw [L.pieceBdCount_eq]
    exact Finset.card_pos.mpr (L.pieceBd_nonempty hv.rep_bd hv.rep_mem p)
  have kn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hk1 : 1 ≤ (L.piece p).card :=
    Finset.card_pos.mpr ⟨L.rep p, L.mem_piece.mpr (hv.rep_mem p)⟩
  have kk : (L.piece p).card * (L.piece p).card ≤ n * n := Nat.mul_le_mul kn kn
  have big : 9 * (n + 1) + n * n + 17 ≤ seg n := by nlinarith
  have hℓ : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have Δn : ctx.Δ ≤ n := (Nat.le_self_pow (by norm_num) _).trans hsq
  have hU : 4 * ctx.Δ < (n + 2) * (n + 2) := by nlinarith
  unfold smPiece37 smPost37

  refine MemSpec.bind (smPre37_spec h p i0 hi0 c180 c177 c178) ?_
  rintro c1 m1 ⟨top, rep, d181, repC, hcov, htop, d128, d129, h1, F1, cost1⟩
  have topPos : 0 < top := top_pos37_of_eq L ctx.graph ctx.Δ ctx.Δ i0 hs hsq htop
  have topN : top ≤ n := htop ▸ canonical_le_n L _ _ _ p

  refine MemSpec.bind (smallInside74_static h1 d128 d129 (by omega) (by omega)) ?_
  rintro c2 m2 ⟨blk, f2, cost2⟩
  have F2 : FrameOn (smWp37 n) m m2 :=
    (F1.mono fun x hx ↦ smWp_sub37 hx).trans (f2.mono fun x hx ↦ by unfold smWp37 smWp; omega)
  have h2 : Static74 m2 ctx L := sm37_static h F2 fun x hx ↦ smWp37_sub (Or.inl hx)
  have repC2 : ∀ c : Fin top, Holds m2 (segBase n 27 + 8 * n + 9 + c) (rep c) := fun c ↦ by
    have cl : (c : ℕ) < n := lt_of_lt_of_le c.isLt topN
    exact (repC c).frameOn f2 (by omega) (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, sem, -, -, -⟩ :=
    classifier_link37 h p i0 hi0 rep (L.bdAt i0) repC2 hcov htop hU

  refine MemSpec.bind (smMid37_spec h2 p i0 hi0 hsq rep topPos repC2 hcov htop
    (c180.frameOn F2 (by omega) (by unfold smWp37 smWp; omega))
    (c178.frameOn F2 (by omega) (by unfold smWp37 smWp; omega))
    (c179.frameOn F2 (by omega) (by unfold smWp37 smWp; omega))
    (d181.frameOn f2 (by omega) (by omega))) ?_
  rintro c3 m3 ⟨OUT, outLo, outHi, c54, c55, outs, f3, cost3⟩
  have F3 : FrameOn (smWp37 n) m m3 := F2.trans (f3.mono fun x hx ↦ by unfold smWp37 smWp; omega)
  have h3 : Static74 m3 ctx L := sm37_static h F3 fun x hx ↦ smWp37_sub (Or.inl hx)

  have IPeq := smPiece37_value L hv ctx.graph p (L.bdAt i0)
    (outVal37 L (G := ctx.graph) p n top (repNat37 rep (L.bdAt i0)))
    fun s hs ↦ sem s hs n le_rfl
  have IPle : (L.piece p).sup (L.smallEcc ctx.graph p n (univ.image (Fin.elim0 : Fin 0 → Fin n)))
      ≤ n := by
    have e := sm_pieceEccMax_le (L := L) hc p
    rw [← IPeq] at e
    exact (le_max_right _ _).trans e

  refine MemSpec.mono (smTail37_spec h3 p outLo outHi
    (fun j _ ↦ outVal37_le_cap L p n top _ _) outs c54 c55
    (c180.frameOn F3 (by omega) (by unfold smWp37 smWp; omega))
    (c178.frameOn F3 (by omega) (by unfold smWp37 smWp; omega))
    (c179.frameOn F3 (by omega) (by unfold smWp37 smWp; omega))
    (c208.frameOn F3 (by omega) (by unfold smWp37 smWp; omega)) ha
    (fun a' b' ha' hb' ↦ by
      have r := cc_row_lt ha' hb'
      exact (blk a' b' ha' hb').frameOn f3 (by omega) (by omega))
    IPle) ?_
  rintro c4 m4 ⟨hfin, f4, cost4⟩
  refine ⟨?_, ?_, ?_⟩
  · rwa [max_assoc, IPeq] at hfin
  · exact (F3.mono fun x hx ↦ Or.inl hx).trans (f4.mono fun x hx ↦ by unfold smWp37 smWp; omega)
  · rw [smPieceBound37_eq cSm37 ctx L p i0 hi0]
    have := smPiece37_cost_arith (k := (L.piece p).card) (b := (L.pieceBd p).card) (n := n)
      (ℓ := Nat.clog 2 (n + 2))
      (π := ((smOutside37 L p).image (projKey L ctx.graph ctx.Δ i0 (L.pieceBd p))).card)
      (S := treeClassSum L ctx.graph ctx.Δ i0 (smOutside37 L p)
        (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p))
      (c1 := c1) (c2 := c2) (c4 := c3 - 800)
      (c5 := 37 * (L.piece p).card + 857) (c8 := (62 * L.pieceBdCount p + 87) *
        (0 + (L.piece p).card) * (L.piece p).card + 65 * (L.piece p).card + 250)
      hk1 hb1 (by omega) hℓ cost1 cost2 (by omega) (by omega) le_rfl
    omega

end BeyondImp037SmPiece

#print axioms BeyondImp037SmPiece.smWp37_sub
#print axioms BeyondImp037SmPiece.smWp_sub37
#print axioms BeyondImp037SmPiece.sm37_static
#print axioms BeyondImp037SmPiece.sm37_ready
#print axioms BeyondImp037SmPiece.top_pos37
#print axioms BeyondImp037SmPiece.top_pos37_of_eq
#print axioms BeyondImp037SmPiece.smPre37Max_succ
#print axioms BeyondImp037SmPiece.smPre37Max_le
#print axioms BeyondImp037SmPiece.smMaxBody37_spec
#print axioms BeyondImp037SmPiece.smMaxLoop37_spec
#print axioms BeyondImp037SmPiece.smMax37_spec
#print axioms BeyondImp037SmPiece.smAnsUpd37_spec
#print axioms BeyondImp037SmPiece.smSetA37_spec
#print axioms BeyondImp037SmPiece.smSetB37_spec
#print axioms BeyondImp037SmPiece.smSetC37_spec
#print axioms BeyondImp037SmPiece.smSetup37_spec
#print axioms BeyondImp037SmPiece.smPre37_spec
#print axioms BeyondImp037SmPiece.smPiece37_inside_entry
#print axioms BeyondImp037SmPiece.smSrc37_lt
#print axioms BeyondImp037SmPiece.smSrc37_image
#print axioms BeyondImp037SmPiece.viaBd_le_cap37
#print axioms BeyondImp037SmPiece.outVal37_le_cap
#print axioms BeyondImp037SmPiece.bdMinKey_le37
#print axioms BeyondImp037SmPiece.smallEcc_empty37
#print axioms BeyondImp037SmPiece.smPiece37_value
#print axioms BeyondImp037SmPiece.smPiece37_cost_arith
#print axioms BeyondImp037SmPiece.smLay37
#print axioms BeyondImp037SmPiece.smMid37_spec
#print axioms BeyondImp037SmPiece.smTail37_spec
#print axioms BeyondImp037SmPiece.smPiece37_spec
