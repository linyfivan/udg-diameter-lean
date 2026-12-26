module

public import BeyondImp033DriverAudit
public import BeyondImp033CallAudit
public import BeyondImp036OrderAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp036OrdBuild

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw BeyondImp033Driver BeyondImp036Order
  BeyondImp036Partition

section Sample

variable {n : ℕ}

@[expose] public def SampleAt36 (n B K : ℕ) (w : Fin K → Fin n) (m : Mem (wordWidth 96 n)) :
    Prop :=
  256 ≤ B ∧ B + K ≤ segBase n 37 ∧ ∀ i : Fin K, Holds m (B + i.val) (w i).val

public theorem SampleAt36.of_frame {B K : ℕ} {w : Fin K → Fin n} {m m' : Mem (wordWidth 96 n)}
    {W : ℕ → Prop} (h : SampleAt36 n B K w m) (f : FrameOn W m m')
    (hW : ∀ a, B ≤ a → a < B + K → ¬ W a) : SampleAt36 n B K w m' := by
  obtain ⟨lB, cap, hs⟩ := h
  have F := lay33_facts n
  refine ⟨lB, cap, fun i ↦ go31_holds_frame (hs i) f ?_ (hW _ (by omega) (by have := i.isLt; omega))⟩
  have := i.isLt
  have e37 : segBase n 37 = 37 * seg n := rfl
  omega

public theorem SampleAt36.fits {B K : ℕ} {w : Fin K → Fin n} {m : Mem (wordWidth 96 n)}
    (h : SampleAt36 n B K w m) : B + K < 2 ^ wordWidth 96 n := by
  have F := lay33_facts n
  have e37 : segBase n 37 = 37 * seg n := rfl
  have := h.2.1
  omega

public theorem drawsAt33_sample {ctx : Section74Context n} {u : Draws33 ctx}
    {m : Mem (wordWidth 96 n)} (h : DrawsAt33 ctx u m) :
    SampleAt36 n (lay33Draws n) (ctx.Δ ^ 2) u m := by
  obtain ⟨cap, hs⟩ := h
  have F := lay33_facts n
  have e37 : segBase n 37 = 37 * seg n := rfl
  refine ⟨by omega, by omega, hs⟩

public theorem sample_drawsAt33 {ctx : Section74Context n} {u : Draws33 ctx}
    {m : Mem (wordWidth 96 n)} (h : SampleAt36 n (lay33Draws n) (ctx.Δ ^ 2) u m)
    (cap : lay33Draws n + ctx.Δ ^ 2 ≤ segBase n 28) : DrawsAt33 ctx u m :=
  ⟨cap, h.2.2⟩

@[expose] public def lay36Sample (n : ℕ) : ℕ := lay33BW n + n

@[expose] public def sample36Writes (n a : ℕ) : Prop := lay36Sample n ≤ a ∧ a < lay36Sample n + n

public theorem lay36Sample_facts (n : ℕ) :
    lay36Sample n = lay31OrdRec n + 6 * n + 64 ∧ lay33Route n + 3 * n ≤ lay36Sample n ∧
    segBase n 28 ≤ lay36Sample n ∧ lay36Sample n + n ≤ segBase n 29 ∧
    (∀ k a, k ≤ 180 → lay36Sample n ≤ a → a < lay36Sample n + n → ¬ build33Writes n k a) ∧
    (∀ a, lay36Sample n ≤ a → a < lay36Sample n + n → ¬ type33Writes n a) := by
  have F := lay33_facts n
  have e : lay36Sample n = lay31OrdRec n + 6 * n + 64 := by
    unfold lay36Sample lay33BW lay33Route; ring
  refine ⟨e, by omega, by omega, by omega, fun k a hk l u h ↦ ?_, fun a l u h ↦ ?_⟩
  · obtain ⟨eS, bS⟩ := slot33_bounds n hk
    unfold build33Writes at h
    omega
  · have := type33W_num n a h
    omega

public theorem lay36Sample_off {K k : ℕ} (hK : K ≤ n) (hk : k ≤ 180) :
    ∀ a, lay36Sample n ≤ a → a < lay36Sample n + K → ¬ build33Writes n k a :=
  fun a l u ↦ (lay36Sample_facts n).2.2.2.2.1 k a hk l (by omega)

end Sample

section Sym

variable {n : ℕ}

@[expose] public def SymCells36 (ctx : Section74Context n) (j : ℕ) (v : View33 ctx.σ) (B s : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  Holds m 147 (lay33OrdCtl n) ∧ Holds m 148 s ∧
    m (BitVec.ofNat _ (lay33OrdCtl n + 0)) = some (.word (bitWord _ (symPar33 v).nbrA)) ∧
    Holds m (lay33OrdCtl n + 1) (symPar33 v).loA ∧ Holds m (lay33OrdCtl n + 2) (symPar33 v).hiA ∧
    m (BitVec.ofNat _ (lay33OrdCtl n + 3)) = some (.word (bitWord _ (symPar33 v).nbrB)) ∧
    Holds m (lay33OrdCtl n + 4) (symPar33 v).loB ∧ Holds m (lay33OrdCtl n + 5) (symPar33 v).hiB ∧
    Holds m (lay33OrdCtl n + 6) (if (symPar33 v).gate then 0 else 1) ∧
    Holds m (lay33OrdCtl n + 7) (depth33 ctx j) ∧
    Holds m (lay33OrdCtl n + 8) (lay33BitA n) ∧ Holds m (lay33OrdCtl n + 9) (lay33BitB n) ∧
    Holds m (lay33OrdCtl n + 10) (lay33Digit n) ∧ Holds m (lay33OrdCtl n + 11) B ∧
    Holds m (lay33OrdCtl n + 12) (regionBase n .input + 1) ∧ Holds m (lay33OrdCtl n + 13) n

public theorem symCells36_draws (ctx : Section74Context n) (j : ℕ) (v : View33 ctx.σ) (s : ℕ)
    (m : Mem (wordWidth 96 n)) :
    SymCells36 ctx j v (lay33Draws n) s m = SymCells33 ctx j v s m := rfl

public theorem SymCells36.of_frame {ctx : Section74Context n} {j : ℕ} {v : View33 ctx.σ}
    {B s : ℕ} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : SymCells36 ctx j v B s m)
    (f : FrameOn W m m')
    (hW : ∀ a, (a = 147 ∨ a = 148 ∨ (lay33OrdCtl n ≤ a ∧ a < lay33OrdCtl n + 14)) → ¬ W a) :
    SymCells36 ctx j v B s m' := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, -, -, -, -, -, -, -, hseg, hw37, -⟩ := ord33_facts n
  obtain ⟨c147, c148, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := h
  have R : ∀ a v, Holds m a v → (a = 147 ∨ a = 148 ∨ (lay33OrdCtl n ≤ a ∧ a < lay33OrdCtl n + 14)) →
      Holds m' a v := fun a v h ha ↦ go31_holds_frame h f (by omega) (hW a ha)
  refine ⟨R _ _ c147 (by omega), R _ _ c148 (by omega),
    (f.read (by omega) (hW _ (by omega))).trans q0, R _ _ q1 (by omega), R _ _ q2 (by omega),
    (f.read (by omega) (hW _ (by omega))).trans q3, R _ _ q4 (by omega), R _ _ q5 (by omega),
    R _ _ q6 (by omega), R _ _ q7 (by omega), R _ _ q8 (by omega), R _ _ q9 (by omega),
    R _ _ q10 (by omega), R _ _ q11 (by omega), R _ _ q12 (by omega), R _ _ q13 (by omega)⟩

public theorem SymCells36.of_frame' {ctx : Section74Context n} {j : ℕ} {v : View33 ctx.σ}
    {B s s' : ℕ} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : SymCells36 ctx j v B s m)
    (f : FrameOn W m m')
    (hW : ∀ a, (a = 147 ∨ (lay33OrdCtl n ≤ a ∧ a < lay33OrdCtl n + 14)) → ¬ W a)
    (h148 : Holds m' 148 s') : SymCells36 ctx j v B s' m' := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, -, -, -, -, -, -, -, hseg, hw37, -⟩ := ord33_facts n
  obtain ⟨c147, -, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := h
  have R : ∀ a v, Holds m a v → (a = 147 ∨ (lay33OrdCtl n ≤ a ∧ a < lay33OrdCtl n + 14)) →
      Holds m' a v := fun a v h ha ↦ go31_holds_frame h f (by omega) (hW a ha)
  exact ⟨R _ _ c147 (by omega), h148,
    (f.read (by omega) (hW _ (by omega))).trans q0, R _ _ q1 (by omega), R _ _ q2 (by omega),
    (f.read (by omega) (hW _ (by omega))).trans q3, R _ _ q4 (by omega), R _ _ q5 (by omega),
    R _ _ q6 (by omega), R _ _ q7 (by omega), R _ _ q8 (by omega), R _ _ q9 (by omega),
    R _ _ q10 (by omega), R _ _ q11 (by omega), R _ _ q12 (by omega), R _ _ q13 (by omega)⟩

set_option maxHeartbeats 4000000 in

public theorem sym36_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {B K : ℕ} (w : Fin K → Fin n) (j : ℕ)
    (v : View33 ctx.σ) (s : Fin K) (st : Static74 m ctx L) (ready : Ready n ctx m)
    (sample : SampleAt36 n B K w m) (hoff : ∀ a, B ≤ a → a < B + K → ¬ symbol33Writes n a)
    (hk : depth33 ctx j < 2 ^ wordWidth 96 n) (cells : SymCells36 ctx j v B s m) :
    MemSpec (sym33Program bfs) m fun k m' ↦
      (∀ x : Fin n, Holds m' (lay33Digit n + x) (symbol33 ctx j v (w s) x)) ∧
      Static74 m' ctx L ∧ Ready n ctx m' ∧ SampleAt36 n B K w m' ∧ FrameOn (sym33W n) m m' ∧
      k ≤ symCost33 T n := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, -, -, eDr, e27, e28, -, -, hseg, hw37, eIn, -⟩ :=
    ord33_facts n
  obtain ⟨c147, c148, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := cells
  obtain ⟨pA1, pA2, pB1, pB2⟩ := symPar33_le st.sigma_eq v
  have hs := s.isLt
  have sample0 := sample
  have fitS := sample.fits
  obtain ⟨lB, cap, dr⟩ := sample
  have du := dr s
  have hW : 256 ≤ 2 ^ wordWidth 96 n := by omega
  have hoff' : ∀ a, B ≤ a → a < B + K → ¬ sym33W n a := fun a l u h ↦ hoff a l u (sym33W_sub n a h)
  unfold sym33Program

  refine MemSpec.bind (symSetA_spec (Pb := lay33OrdCtl n) (DR := B)
    (IN := regionBase n .input + 1) (s := s.val) hW (by omega) (by omega) lB (by omega)
    c147 c148 q0 q1 q2 q7 q8 q11 q12 du) ?_
  rintro k1 m1 ⟨a129, a130, a131, a132, a133, a136, a137, f1, hk1⟩
  have st1 : Static74 m1 ctx L := go31_static_of_frame st (f1.mono fun a h ↦ by omega)
  have rd1 : Ready n ctx m1 := go31_ready_of_frame hbfs ready (f1.mono fun a h ↦ by omega)

  refine MemSpec.bind (rowReport_spec hbfs (C := 128) (P := lay33BitA n) (r := 0)
    (k := depth33 ctx j) (lo := (symPar33 v).loA) (hi := (symPar33 v).hiA)
    (nbr := (symPar33 v).nbrA) (w s) st1 rd1 (by norm_num) (by norm_num) (by omega) (by omega) hk
    (by omega) (by omega) a129 a130 a131 a132 a133 a136 a137) ?_
  rintro k2 m2 ⟨wA, -, r2, rd2, st2, f2, hk2⟩
  have fT2 : FrameOn (sym33W n) m m2 :=
    (f1.mono fun a h ↦ by unfold sym33W; omega).trans (f2.mono fun a h ↦ by unfold sym33W; omega)
  have R2 : ∀ a v, Holds m a v → a < 2 ^ wordWidth 96 n → ¬ sym33W n a → Holds m2 a v :=
    fun a v h fa wa ↦ go31_holds_frame h fT2 fa wa
  have b130 : Holds m2 130 (depth33 ctx j) := go31_holds_frame a130 f2 (by omega) (by omega)
  have b136 : Holds m2 136 (regionBase n .input + 1 + 2 * (w s : ℕ)) :=
    go31_holds_frame a136 f2 (by omega) (by omega)

  refine MemSpec.bind (symSetB_spec (Pb := lay33OrdCtl n) hW (by omega) (by omega)
    (R2 _ _ c147 (by omega) (by unfold sym33W; omega))
    ((fT2.read (by omega) (by unfold sym33W; omega)).trans q3)
    (R2 _ _ q4 (by omega) (by unfold sym33W; omega)) (R2 _ _ q5 (by omega) (by unfold sym33W; omega))
    (R2 _ _ q9 (by omega) (by unfold sym33W; omega))) ?_
  rintro k3 m3 ⟨c129, c131, c132, c133, f3, hk3⟩
  have st3 : Static74 m3 ctx L := go31_static_of_frame st2 (f3.mono fun a h ↦ by omega)
  have rd3 : Ready n ctx m3 := go31_ready_of_frame hbfs rd2 (f3.mono fun a h ↦ by omega)

  refine MemSpec.bind (rowReport_spec hbfs (C := 128) (P := lay33BitB n) (r := 0 + 1)
    (k := depth33 ctx j) (lo := (symPar33 v).loB) (hi := (symPar33 v).hiB)
    (nbr := (symPar33 v).nbrB) (w s) st3 rd3 (by norm_num) (by norm_num) (by omega) (by omega) hk
    (by omega) (by omega) c129 (go31_holds_frame b130 f3 (by omega) (by omega)) c131 c132 c133
    (go31_holds_frame b136 f3 (by omega) (by omega))
    (go31_holds_frame r2 f3 (by omega) (by omega))) ?_
  rintro k4 m4 ⟨wB, -, -, rd4, st4, f4, hk4⟩
  have fT4 : FrameOn (sym33W n) m m4 :=
    (fT2.trans (f3.mono fun a h ↦ by unfold sym33W; omega)).trans
      (f4.mono fun a h ↦ by unfold sym33W; omega)
  have R4 : ∀ a v, Holds m a v → a < 2 ^ wordWidth 96 n → ¬ sym33W n a → Holds m4 a v :=
    fun a v h fa wa ↦ go31_holds_frame h fT4 fa wa
  have hA4 : ∀ x : Fin n, Holds m4 (lay33BitA n + x) (rowA33 ctx j v (w s) x).toNat := by
    intro x
    have hx := x.isLt
    have h2 := holds_of_posWords wA x
    exact go31_holds_frame (go31_holds_frame h2 f3 (by omega) (by omega)) f4 (by omega)
      (by omega)
  have hB4 : ∀ x : Fin n, Holds m4 (lay33BitB n + x) (rowB33 ctx j v (w s) x).toNat :=
    fun x ↦ holds_of_posWords wB x

  refine MemSpec.mono (symScan_spec (Pb := lay33OrdCtl n) (g0 := (symPar33 v).gate) hW
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (R4 _ _ c147 (by omega) (by unfold sym33W; omega)) (R4 _ _ q6 (by omega) (by unfold sym33W; omega))
    (R4 _ _ q8 (by omega) (by unfold sym33W; omega)) (R4 _ _ q9 (by omega) (by unfold sym33W; omega))
    (R4 _ _ q10 (by omega) (by unfold sym33W; omega))
    (R4 _ _ q13 (by omega) (by unfold sym33W; omega)) hA4 hB4) ?_
  rintro k5 m5 ⟨dig, f5, hk5⟩
  have fT5 : FrameOn (sym33W n) m m5 :=
    fT4.trans (f5.mono fun a h ↦ by unfold sym33W; omega)
  refine ⟨fun x ↦ (dig x).trans (holds_word_congr ?_),
    go31_static_of_frame st4 (f5.mono fun a h ↦ by omega),
    go31_ready_of_frame hbfs rd4 (f5.mono fun a h ↦ by omega),
    sample0.of_frame fT5 hoff', fT5, ?_⟩
  · rw [symbol33_val_eq]
    unfold symGate33
    split_ifs <;> rfl
  · unfold symCost33
    omega

end Sym

section Build

variable {n : ℕ}

@[expose] public def OrdInv36 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ) (v : View33 ctx.σ) (B K : ℕ)
    (w : Fin K → Fin n) (k : ℕ) (m₀ : Mem (wordWidth 96 n)) (i : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  i ≤ K ∧ Holds m 171 i ∧
    (∃ bx bz : ℕ, ((bx = lay33X n ∧ bz = lay33Y n) ∨ (bx = lay33Y n ∧ bz = lay33X n)) ∧
      Holds m 172 bx ∧ Holds m 173 bz ∧
      PositionWords bx ((lsdFrom (symbol33 ctx j v) w i (List.finRange n)).map Fin.val) m) ∧
    Static74 m ctx L ∧ Ready n ctx m ∧ SampleAt36 n B K w m ∧ (∃ s, SymCells36 ctx j v B s m) ∧
    OrdCells33 n K (lay31OrdSlot n k) m ∧ FrameOn (build33Writes n k) m₀ m

set_option maxHeartbeats 8000000 in

public theorem ord36Body_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {B K : ℕ} (w : Fin K → Fin n) (j : ℕ) (v : View33 ctx.σ) {k : ℕ}
    (hk180 : k ≤ 180) (hoff : ∀ a, B ≤ a → a < B + K → ¬ build33Writes n k a)
    (hd : depth33 ctx j < 2 ^ wordWidth 96 n) {m₀ m : Mem (wordWidth 96 n)} {i : ℕ}
    (inv : OrdInv36 Ready ctx L j v B K w k m₀ (i + 1) m) :
    MemSpec (ord33Body bfs) m fun c m' ↦
      OrdInv36 Ready ctx L j v B K w k m₀ i m' ∧ c ≤ ordBodyCost33 T n := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, eX, eY, eDr, e27, e28, e29, eR, hseg, hw37, eIn, eOrd⟩ :=
    ord33_facts n
  obtain ⟨hiK, c171, ⟨bx, bz, hxz, c172, c173, wX⟩, st, rd, dw, ⟨s0, sc⟩, oc, F⟩ := inv
  obtain ⟨eS, bS⟩ := slot33_bounds n hk180
  have hi : i < K := by omega
  have hW : 256 ≤ 2 ^ wordWidth 96 n := by omega
  have hxz' : (bx = 28 * seg n ∧ bz = 28 * seg n + n) ∨ (bx = 28 * seg n + n ∧ bz = 28 * seg n) := by
    rw [eX, eY] at hxz; exact hxz
  have hperm := lsdFrom_perm (symbol33 ctx j v) w (List.finRange n) (i + 1)
  have hlen : (lsdFrom (symbol33 ctx j v) w (i + 1) (List.finRange n)).length = n := by
    rw [hperm.length_eq, List.length_finRange]
  have hnd : (lsdFrom (symbol33 ctx j v) w (i + 1) (List.finRange n)).Nodup :=
    hperm.nodup_iff.2 (List.nodup_finRange n)
  have fitS := dw.fits
  have lB := dw.1
  have offB : ∀ W : ℕ → Prop, (∀ a, W a → build33Writes n k a) → ∀ a, B ≤ a → a < B + K → ¬ W a :=
    fun W hW' a l u h ↦ hoff a l u (hW' a h)
  unfold ord33Body

  refine MemSpec.bind (ordPre_spec (i := i) hW c171) ?_
  rintro c1 m1 ⟨d171, d148, f1, hc1⟩
  have st1 : Static74 m1 ctx L := go31_static_of_frame st (f1.mono fun a h ↦ by omega)
  have rd1 : Ready n ctx m1 := go31_ready_of_frame hbfs rd (f1.mono fun a h ↦ by omega)
  have dw1 : SampleAt36 n B K w m1 := dw.of_frame f1 fun a h1 h2 ↦ by omega
  have sc1 : SymCells36 ctx j v B i m1 := sc.of_frame' f1 (fun a h ↦ by omega) d148

  refine MemSpec.bind (sym36_spec hbfs w j v ⟨i, hi⟩ st1 rd1 dw1
    (offB _ fun a h ↦ symbol_sub_build33 n k a h) hd sc1) ?_
  rintro c2 m2 ⟨dig, st2, rd2, dw2, f2, hc2⟩
  have sc2 : SymCells36 ctx j v B i m2 := sc1.of_frame f2 fun a h ↦ by unfold sym33W; omega
  have sc2' := sc2
  obtain ⟨g147, -, -, -, -, -, -, -, -, -, -, -, g10, -, -, g13⟩ := sc2'
  have e172 : Holds m2 172 bx := go31_holds_frame (go31_holds_frame c172 f1 (by omega) (by omega))
    f2 (by omega) (by unfold sym33W; omega)
  have e173 : Holds m2 173 bz := go31_holds_frame (go31_holds_frame c173 f1 (by omega) (by omega))
    f2 (by omega) (by unfold sym33W; omega)
  have wX2 : PositionWords bx
      ((lsdFrom (symbol33 ctx j v) w (i + 1) (List.finRange n)).map Fin.val) m2 := by
    refine posWords_frame f2 (posWords_frame f1 wX (by simp only [List.length_map]; omega)
      fun a h1 h2 ↦ by omega) (by simp only [List.length_map]; omega) fun a h1 h2 ↦ ?_
    simp only [List.length_map] at h2
    unfold sym33W; omega

  refine MemSpec.bind (ordSfpSet_spec hW (by omega) (by omega) g147 g10 g13 e172 e173) ?_
  rintro c3 m3 ⟨h154, h155, h156, h157, f3, hc3⟩
  have wX3 : PositionWords bx
      ((lsdFrom (symbol33 ctx j v) w (i + 1) (List.finRange n)).map Fin.val) m3 :=
    posWords_frame f3 wX2 (by simp only [List.length_map]; omega) fun a h1 h2 ↦ by omega
  have dig3 : ∀ x : Fin n, Holds m3 (lay33Digit n + x) (symbol33 ctx j v (w ⟨i, hi⟩) x) :=
    fun x ↦ go31_holds_frame (dig x) f3 (by have := x.isLt; omega) (by have := x.isLt; omega)
  have lay : SfpLayout (wordWidth 96 n) ctl33Sfp bx (lay33Digit n) bz n n := by
    obtain ⟨l1, l2⟩ := (layout33Ok n).sfpLay
    rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact l1
    · exact l2

  refine MemSpec.bind (stableFourPass33_spec (symbol33 ctx j v (w ⟨i, hi⟩))
    (lsdFrom (symbol33 ctx j v) w (i + 1) (List.finRange n)) m3 hnd hlen lay h154 h155 h156 h157
    wX3 dig3) ?_
  rintro c4 m4 ⟨wY, -, -, -, -, fS, hc4⟩
  rw [← lsdFrom_step (symbol33 ctx j v) w hi] at wY
  have fS' : FrameOn (fun a ↦ (152 ≤ a ∧ a < 171) ∨ (bz ≤ a ∧ a < bz + n)) m3 m4 :=
    fS.mono fun a h ↦ by unfold sfpWrites ctl33Sfp at h; omega

  refine MemSpec.mono (ordSwap_spec hW
    (go31_holds_frame (go31_holds_frame e172 f3 (by omega) (by omega)) fS' (by omega) (by omega))
    (go31_holds_frame (go31_holds_frame e173 f3 (by omega) (by omega)) fS' (by omega) (by omega)))
    ?_
  rintro c5 m5 ⟨h172, h173, f5, hc5⟩
  have fB : FrameOn (fun a ↦ a = 171 ∨ a = 148 ∨ sym33W n a ∨ (154 ≤ a ∧ a < 158) ∨
      ((152 ≤ a ∧ a < 171) ∨ (bz ≤ a ∧ a < bz + n)) ∨ (172 ≤ a ∧ a < 175)) m m5 :=
    (((f1.mono fun a h ↦ by omega).trans (f2.mono fun a h ↦ Or.inr (Or.inr (Or.inl h)))).trans
      ((f3.mono fun a h ↦ by omega).trans
        ((fS'.mono fun a h ↦ by omega).trans (f5.mono fun a h ↦ by omega))))
  have f25 : FrameOn (fun a ↦ (154 ≤ a ∧ a < 158) ∨
      ((152 ≤ a ∧ a < 171) ∨ (bz ≤ a ∧ a < bz + n)) ∨ (172 ≤ a ∧ a < 175)) m2 m5 :=
    (f3.mono fun a h ↦ by omega).trans ((fS'.mono fun a h ↦ by omega).trans (f5.mono fun a h ↦ by omega))
  have f25B : ∀ a, ((154 ≤ a ∧ a < 158) ∨
      ((152 ≤ a ∧ a < 171) ∨ (bz ≤ a ∧ a < bz + n)) ∨ (172 ≤ a ∧ a < 175)) → build33Writes n k a :=
    fun a h ↦ by unfold build33Writes; omega
  refine ⟨⟨by omega, ?_, ⟨bz, bx, by omega, h172, h173, ?_⟩, ?_, ?_, ?_, ⟨i, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact go31_holds_frame (go31_holds_frame d171 f2 (by omega) (by unfold sym33W; omega)) f25
      (by omega) (by omega)
  · refine posWords_frame f5 wY ?_ fun a h1 h2 ↦ ?_
    · have := (lsdFrom_perm (symbol33 ctx j v) w (List.finRange n) i).length_eq
      simp only [List.length_map, List.length_finRange] at this ⊢
      omega
    · have := (lsdFrom_perm (symbol33 ctx j v) w (List.finRange n) i).length_eq
      simp only [List.length_map, List.length_finRange] at this h2
      omega
  · exact go31_static_of_frame st2 (f25.mono fun a h ↦ by omega)
  · exact go31_ready_of_frame hbfs rd2 (f25.mono fun a h ↦ by omega)
  · exact dw2.of_frame f25 (offB _ f25B)
  · exact sc2.of_frame f25 fun a h ↦ by omega
  · exact oc.of_frame fB fun a h1 h2 ↦ by unfold sym33W; omega
  · refine F.trans (fB.mono fun a h ↦ ?_)
    unfold sym33W at h
    unfold build33Writes cstackBase
    omega
  · unfold ordBodyCost33
    omega

set_option maxHeartbeats 8000000 in

public theorem ord36_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {B K : ℕ} (w : Fin K → Fin n) (j : ℕ)
    (v : View33 ctx.σ) {k : ℕ} (hk180 : k ≤ 180) (st : Static74 m ctx L) (ready : Ready n ctx m)
    (sample : SampleAt36 n B K w m) (hoff : ∀ a, B ≤ a → a < B + K → ¬ build33Writes n k a)
    (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (cells : ∃ s, SymCells36 ctx j v B s m) (ocells : OrdCells33 n K (lay31OrdSlot n k) m) :
    MemSpec (ord33Program bfs) m fun c m' ↦
      OrderWords31 m' (lay31OrdSlot n k) (order33 ctx j v w) ∧
      Static74 m' ctx L ∧ Ready n ctx m' ∧ SampleAt36 n B K w m' ∧
      FrameOn (build33Writes n k) m m' ∧ c ≤ ordCost33 T n K := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, eX, eY, eDr, e27, e28, e29, eR, hseg, hw37, eIn, eOrd⟩ :=
    ord33_facts n
  obtain ⟨eS, bS⟩ := slot33_bounds n hk180
  have hW : 256 ≤ 2 ^ wordWidth 96 n := by omega
  have fitS := sample.fits
  have lB := sample.1
  obtain ⟨s0, sc⟩ := cells
  have sc' := sc
  obtain ⟨c147, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c13⟩ := sc'
  have oc' := ocells
  obtain ⟨c14, c15, c16, c17, c18⟩ := oc'
  have offB : ∀ W : ℕ → Prop, (∀ a, W a → build33Writes n k a) → ∀ a, B ≤ a → a < B + K → ¬ W a :=
    fun W hW' a l u h ↦ hoff a l u (hW' a h)
  unfold ord33Program

  refine MemSpec.bind (ordInitA_spec hW (by omega) (by omega) c147 c13 c14) ?_
  rintro k1 m1 ⟨d128, d129, f1, hk1⟩
  refine MemSpec.bind (go31Iota_spec (K := n) (A := lay33X n) hW (by omega) (by omega) d128 d129) ?_
  rintro k2 m2 ⟨iota, f2, hk2⟩
  have f12 : FrameOn (fun a ↦ (128 ≤ a ∧ a < 131) ∨ (lay33X n ≤ a ∧ a < lay33X n + n)) m m2 :=
    (f1.mono fun a h ↦ by omega).trans f2
  have R2 : ∀ a val, Holds m a val → a < 2 ^ wordWidth 96 n → (a < 128 ∨ 131 ≤ a) →
      (a < lay33X n ∨ lay33X n + n ≤ a) → Holds m2 a val :=
    fun a val h fa h1 h2 ↦ go31_holds_frame h f12 fa (by omega)
  refine MemSpec.bind (ordInitB_spec hW (by omega) (by omega)
    (R2 _ _ c147 (by omega) (by omega) (by omega)) (R2 _ _ c14 (by omega) (by omega) (by omega))
    (R2 _ _ c15 (by omega) (by omega) (by omega)) (R2 _ _ c18 (by omega) (by omega) (by omega))) ?_
  rintro k3 m3 ⟨d172, d173, d171, f3, hk3⟩
  have f13 : FrameOn (fun a ↦ (128 ≤ a ∧ a < 131) ∨ (lay33X n ≤ a ∧ a < lay33X n + n) ∨
      (171 ≤ a ∧ a < 174)) m m3 :=
    (f12.mono fun a h ↦ by omega).trans (f3.mono fun a h ↦ by omega)
  have f13B : ∀ a, ((128 ≤ a ∧ a < 131) ∨ (lay33X n ≤ a ∧ a < lay33X n + n) ∨
      (171 ≤ a ∧ a < 174)) → build33Writes n k a := fun a h ↦ by unfold build33Writes; omega
  have wX3 : PositionWords (lay33X n)
      ((lsdFrom (symbol33 ctx j v) w K (List.finRange n)).map Fin.val) m3 := by
    rw [lsdFrom_of_le _ w le_rfl]
    refine posWords_frame f3 (posWords_of_fin (g := Fin.val) fun x ↦ iota x.val x.isLt) ?_
      fun a h1 h2 ↦ ?_
    · simp only [List.length_map, List.length_finRange]; omega
    · simp only [List.length_map, List.length_finRange] at h2; omega
  have inv0 : OrdInv36 Ready ctx L j v B K w k m K m3 := by
    refine ⟨le_rfl, d171, ⟨lay33X n, lay33Y n, Or.inl ⟨rfl, rfl⟩, d172, d173, wX3⟩,
      go31_static_of_frame st (f13.mono fun a h ↦ by omega),
      go31_ready_of_frame hbfs ready (f13.mono fun a h ↦ by omega),
      sample.of_frame f13 (offB _ f13B),
      ⟨s0, sc.of_frame f13 fun a h ↦ by omega⟩, ocells.of_frame f13 fun a h1 h2 ↦ by omega,
      f13.mono f13B⟩

  refine MemSpec.bind (MemSpec.countdown_const (c := ordBodyCost33 T n)
    (OrdInv36 Ready ctx L j v B K w k m) (by omega)
    (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ ord36Body_spec hbfs w j v hk180 hoff hd h) (N := K) inv0) ?_
  rintro k4 m4 ⟨⟨-, -, ⟨bx, bz, hxz, e172, -, wX⟩, st4, rd4, dw4, ⟨s4, sc4⟩, oc4, F4⟩, hk4⟩
  rw [(lsdFrom_zero_order33 ctx j v w).1] at wX
  have hxz' : bx = 28 * seg n ∨ bx = 28 * seg n + n := by rw [eX, eY] at hxz; omega
  have sc4' := sc4
  obtain ⟨g147, -, -, -, -, -, -, -, -, -, -, -, -, -, -, g13⟩ := sc4'
  obtain ⟨g14, g15, g16, g17, g18⟩ := oc4

  refine MemSpec.bind (ordOutSet_spec hW (by omega) (by omega) g147 g13 g16 g17 e172) ?_
  rintro k5 m5 ⟨h128, h129, h130, h131, h134, f5, hk5⟩
  have hl : ((orderList33 ctx j v w).map Fin.val).length = n := by
    rw [List.length_map, orderList33_length]
  have wX5 : PositionWords bx ((orderList33 ctx j v w).map Fin.val) m5 :=
    posWords_frame f5 wX (by omega) fun a h1 h2 ↦ by omega
  refine MemSpec.mono (go31Out_spec (T := bx) (OUT := lay31OrdSlot n k) hW (by omega) (by omega)
    (by omega) (by omega) hl ((orderList33_nodup ctx j v w).map Fin.val_injective)
    (fun x hx ↦ by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact y.isLt) h128 h129 h130 h131 h134 wX5) ?_
  rintro k6 m6 ⟨out, f6, hk6⟩
  have f46 : FrameOn (fun a ↦ (128 ≤ a ∧ a < 135) ∨
      (lay31OrdSlot n k ≤ a ∧ a < lay31OrdSlot n k + 2 * n)) m4 m6 :=
    (f5.mono fun a h ↦ by omega).trans f6
  refine ⟨orderWords31_of_out ?_, go31_static_of_frame st4 (f46.mono fun a h ↦ by omega),
    go31_ready_of_frame hbfs rd4 (f46.mono fun a h ↦ by omega),
    dw4.of_frame f46 (offB _ fun a h ↦ by unfold build33Writes; omega),
    F4.trans (f46.mono fun a h ↦ by unfold build33Writes; omega), ?_⟩
  · rw [← order33_listing, List.map_map] at out
    exact out
  · unfold ordCost33
    have : (ordBodyCost33 T n + 4) * K = K * (ordBodyCost33 T n + 4) := by ring
    omega

public theorem ord33_spec_of_ord36
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (u : Draws33 ctx) (j : ℕ) (v : View33 ctx.σ)
    {k : ℕ} (hk180 : k ≤ 180) (st : Static74 m ctx L) (ready : Ready n ctx m)
    (draws : DrawsAt33 ctx u m) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (cells : ∃ s, SymCells33 ctx j v s m) (ocells : OrdCells33 n (ctx.Δ ^ 2) (lay31OrdSlot n k) m) :
    MemSpec (ord33Program bfs) m fun c m' ↦
      OrderWords31 m' (lay31OrdSlot n k) (order33 ctx j v u) ∧
      Static74 m' ctx L ∧ Ready n ctx m' ∧ DrawsAt33 ctx u m' ∧
      FrameOn (build33Writes n k) m m' ∧ c ≤ ordCost33 T n (ctx.Δ ^ 2) := by
  have cap := draws.1
  have F := lay33_facts n
  have hoff : ∀ a, lay33Draws n ≤ a → a < lay33Draws n + ctx.Δ ^ 2 → ¬ build33Writes n k a :=
    fun a l u ↦ (draws33_keep n a (by omega) (by omega)).2.2.2.1 k hk180
  refine MemSpec.mono (ord36_spec hbfs u j v hk180 st ready (drawsAt33_sample draws) hoff hd
    (by obtain ⟨s, h⟩ := cells; exact ⟨s, h⟩) ocells) ?_
  rintro c m' ⟨ow, st', rd', sm', fr, hc⟩
  exact ⟨ow, st', rd', sample_drawsAt33 sm' cap, fr, hc⟩

end Build

section Call

variable {n : ℕ}

@[expose] public def os36Patch (cB cK : ℕ) : Stmt :=
  .seq (storeWordDeref cB 147 11) (storeWordDeref cK 147 18)

set_option maxHeartbeats 1000000 in
public theorem os36Patch_spec {w : ℕ} {m : Mem w} {Pb B K cB cK : ℕ} (hw : 256 ≤ 2 ^ w)
    (lP : 256 ≤ Pb) (fP : Pb + 19 < 2 ^ w) (hcB : cB < 256) (hcK : cK < 256)
    (c147 : Holds m 147 Pb) (cb : Holds m cB B) (ck : Holds m cK K) :
    MemSpec (os36Patch cB cK) m fun c m' ↦
      Holds m' (Pb + 11) B ∧ Holds m' (Pb + 18) K ∧
      FrameOn (fun a ↦ a = Pb + 11 ∨ a = Pb + 18) m m' ∧ c ≤ 14 := by
  unfold os36Patch
  mstep storeWordDeref_spec (off := 11) cb c147
  mlast storeWordDeref_spec (off := 18) (by cell_read) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_frame, by omega⟩

@[expose] public def ord36Call (bfs : Stmt) (p : SymPar33) (k cB cK : ℕ) : Stmt :=
  .seq (ordSetup33 p k) (.seq (os36Patch cB cK) (ord33Program bfs))

set_option maxHeartbeats 4000000 in

public theorem ord36Call_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L)
    (dir : Dir31Extra m n) (ready : Ready n ctx m) {j : ℕ} (jc : Holds m 176 j)
    (v : View33 ctx.σ) {p : SymPar33} (hp : symPar33 v = p) {k : ℕ} (hk : k ≤ 180)
    {B K : ℕ} (w : Fin K → Fin n) (sample : SampleAt36 n B K w m)
    (hoff : ∀ a, B ≤ a → a < B + K → ¬ build33Writes n k a)
    (hd : depth33 ctx j < 2 ^ wordWidth 96 n) {cB cK : ℕ} (hcB : 176 ≤ cB ∧ cB < 256)
    (hcK : 176 ≤ cK ∧ cK < 256) (cb : Holds m cB B) (ck : Holds m cK K) :
    MemSpec (ord36Call bfs p k cB cK) m fun c m' ↦
      OrderWords31 m' (lay31OrdSlot n k) (order33 ctx j v w) ∧
      Static74 m' ctx L ∧ Ready n ctx m' ∧ SampleAt36 n B K w m' ∧
      FrameOn (build33Writes n k) m m' ∧ c ≤ ordCost33 T n K + 320 := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, eX, eY, eDr, e27, e28, e29, eR, hseg, hw37, eIn, eOrd⟩ :=
    ord33_facts n
  have hW : 256 ≤ 2 ^ wordWidth 96 n := by omega
  have offB : ∀ W : ℕ → Prop, (∀ a, W a → build33Writes n k a) → ∀ a, B ≤ a → a < B + K → ¬ W a :=
    fun W hW' a l u h ↦ hoff a l u (hW' a h)
  unfold ord36Call
  refine MemSpec.bind (ordSetup33_spec st dir jc v hp hk) ?_
  rintro k₁ m₁ ⟨sc, oc, f₁, c₁⟩
  have W₁ : ∀ a, ordSetup33W n a → a < 192 ∨ regionBase n .labels ≤ a := fun a h ↦ by
    unfold ordSetup33W at h; omega
  have st₁ := go31_static_of_frame st (f₁.mono W₁)
  have ready₁ := go31_ready_of_frame hbfs ready (f₁.mono W₁)
  have sm₁ := sample.of_frame f₁ (offB _ fun a h ↦ ordSetup33W_build n k a h)
  have K1 : ∀ a x, Holds m a x → 176 ≤ a → a < 256 → Holds m₁ a x := fun a x h l u ↦
    go31_holds_frame h f₁ (by omega) (by unfold ordSetup33W; omega)
  have sc' := sc
  obtain ⟨c147, -⟩ := sc'
  refine MemSpec.bind (os36Patch_spec (Pb := lay33OrdCtl n) hW (by omega) (by omega)
    (by omega) (by omega) c147 (K1 _ _ cb hcB.1 hcB.2) (K1 _ _ ck hcK.1 hcK.2)) ?_
  rintro k₂ m₂ ⟨p11, p18, f₂, c₂⟩
  have W₂ : ∀ a, (a = lay33OrdCtl n + 11 ∨ a = lay33OrdCtl n + 18) → build33Writes n k a :=
    fun a h ↦ by unfold build33Writes; omega
  have st₂ := go31_static_of_frame st₁ (f₂.mono fun a h ↦ by omega)
  have ready₂ := go31_ready_of_frame hbfs ready₁ (f₂.mono fun a h ↦ by omega)
  have sm₂ := sm₁.of_frame f₂ (offB _ W₂)

  have sc₂ : SymCells36 ctx j v B 0 m₂ := by
    obtain ⟨g147, g148, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, -, q12, q13⟩ := sc
    have R : ∀ a x, Holds m₁ a x → a < 2 ^ wordWidth 96 n → a ≠ lay33OrdCtl n + 11 →
        a ≠ lay33OrdCtl n + 18 → Holds m₂ a x := fun a x h fa n1 n2 ↦
      go31_holds_frame h f₂ fa (by omega)
    exact ⟨R _ _ g147 (by omega) (by omega) (by omega), R _ _ g148 (by omega) (by omega) (by omega),
      (f₂.read (by omega) (by omega)).trans q0, R _ _ q1 (by omega) (by omega) (by omega),
      R _ _ q2 (by omega) (by omega) (by omega), (f₂.read (by omega) (by omega)).trans q3,
      R _ _ q4 (by omega) (by omega) (by omega), R _ _ q5 (by omega) (by omega) (by omega),
      R _ _ q6 (by omega) (by omega) (by omega), R _ _ q7 (by omega) (by omega) (by omega),
      R _ _ q8 (by omega) (by omega) (by omega), R _ _ q9 (by omega) (by omega) (by omega),
      R _ _ q10 (by omega) (by omega) (by omega), p11, R _ _ q12 (by omega) (by omega) (by omega),
      R _ _ q13 (by omega) (by omega) (by omega)⟩
  have oc₂ : OrdCells33 n K (lay31OrdSlot n k) m₂ := by
    obtain ⟨o14, o15, o16, o17, -⟩ := oc
    exact ⟨go31_holds_frame o14 f₂ (by omega) (by omega),
      go31_holds_frame o15 f₂ (by omega) (by omega), go31_holds_frame o16 f₂ (by omega) (by omega),
      go31_holds_frame o17 f₂ (by omega) (by omega), p18⟩
  refine MemSpec.mono (ord36_spec hbfs w j v hk st₂ ready₂ sm₂ hoff hd ⟨0, sc₂⟩ oc₂) ?_
  rintro k₃ m₃ ⟨ow, st₃, rd₃, sm₃, f₃, c₃⟩
  exact ⟨ow, st₃, rd₃, sm₃,
    ((f₁.mono fun a h ↦ ordSetup33W_build n k a h).trans (f₂.mono W₂)).trans f₃, by omega⟩

end Call

section Ready36

variable {n : ℕ}

@[expose] public def sparseSlot36 (τ : ℕ) : ℕ := 72 + τ

public theorem sparseSlot36_facts {τ : ℕ} (h2 : 2 ≤ τ) (h36 : τ ≤ 36) :
    74 ≤ sparseSlot36 τ ∧ sparseSlot36 τ ≤ 108 ∧ ¬ GlobalSlot33 (sparseSlot36 τ) ∧
    sparseSlot36 τ ≠ slot33StageSrc ∧ sparseSlot36 τ ≠ slot33StageDst ∧
    (32 ≤ n → ∀ a, lay31OrdSlot n (sparseSlot36 τ) ≤ a →
      ¬ (lay31RoundFrame n ≤ a ∧ a < lay31RoundFrame n + 64)) := by
  refine ⟨by unfold sparseSlot36; omega, by unfold sparseSlot36; omega,
    by unfold GlobalSlot33 sparseSlot36; omega, by unfold sparseSlot36 slot33StageSrc; omega,
    by unfold sparseSlot36 slot33StageDst; omega, fun hn a l ↦ ?_⟩
  have fr : lay31RoundFrame n = 29 * seg n + 146 * n := by
    unfold lay31RoundFrame lay31Ord segBase; ring
  have e : lay31OrdSlot n (sparseSlot36 τ) = 29 * seg n + (72 + τ) * (2 * n) := rfl
  have : 74 * (2 * n) ≤ (72 + τ) * (2 * n) := Nat.mul_le_mul_right _ (by omega)
  omega

@[expose] public def SparseOrdersReady36 (ctx : Section74Context n) (L : StaticData74 n)
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx) (j : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∀ t : Fin ctx.σ, 0 < (t : ℕ) →
    OrderWords31 m (lay31OrdSlot n (sparseSlot36 ((t : ℕ) + 1)))
      (sparseOrd36 ctx L ctx.Δ t j u (padS j u))

@[expose] public def OrdersReady36 (ctx : Section74Context n) (L : StaticData74 n)
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx) (j : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  OrdersReady33 ctx u j m ∧ SparseOrdersReady36 ctx L padS u j m

@[expose] public def BatchOrderReady36 (ctx : Section74Context n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx) (j : ℕ)
    (t : Fin ctx.σ) (b : Option (Fin L.G)) (m : Mem (wordWidth 96 n)) : Prop :=
  SlotWords33 m slot33StageSrc (pi36 ctx L ctx.Δ t Ps padS padD j b u)

public theorem pi36_none (ctx : Section74Context n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx) (j : ℕ)
    (t : Fin ctx.σ) :
    pi36 ctx L ctx.Δ t Ps padS padD j none u = sparseOrd36 ctx L ctx.Δ t j u (padS j u) := rfl

public theorem pi36_some (ctx : Section74Context n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx) (j : ℕ)
    (t : Fin ctx.σ) (g : Fin L.G)
    (hI : (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g).Nonempty) :
    pi36 ctx L ctx.Δ t Ps padS padD j (some g) u =
      order33 ctx j (.auxiliary t)
        (denseSample36 L (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g) hI u ctx.Δ ++
          padD j g u).get := by
  show denseOrd36 ctx L t j _ ctx.Δ u (padD j g u) = _
  unfold denseOrd36
  rw [dite_eq_left hI]

@[expose] public noncomputable def denseW36 (ctx : Section74Context n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx) (j : ℕ)
    (t : Fin ctx.σ) (g : Fin L.G)
    (hI : (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g).Nonempty) :
    Fin (denseSample36 L (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g) hI u ctx.Δ ++
      padD j g u).length → Fin n :=
  (denseSample36 L (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g) hI u ctx.Δ ++ padD j g u).get

@[expose] public def sparseW36 (ctx : Section74Context n) (L : StaticData74 n)
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx) (j : ℕ) :
    Fin (sparseSample36 L ctx.Δ u ++ padS j u).length → Fin n :=
  (sparseSample36 L ctx.Δ u ++ padS j u).get

public theorem slotWords33_of_orderWords {m : Mem (wordWidth 96 n)} {k : ℕ} {o : Fin n ≃ Fin n}
    (h : OrderWords31 m (lay31OrdSlot n k) o) : SlotWords33 m k o := fun r ↦ h.1 r

end Ready36

section Addr

variable {n : ℕ}

public theorem build33_off {k a : ℕ} (hk : k ≤ 180) (h : build33Writes n k a) :
    ¬ (176 ≤ a ∧ a < 256) ∧ ¬ (seg n ≤ a ∧ a < 4 * seg n) ∧ ¬ (7 * seg n ≤ a ∧ a < 28 * seg n) ∧
    ¬ (lay33Route n ≤ a ∧ a < segBase n 29) ∧
    (∀ s, s ≤ 180 → s ≠ k → ¬ (lay31OrdSlot n s ≤ a ∧ a < lay31OrdSlot n s + 2 * n)) ∧
    ¬ (segBase n 30 ≤ a ∧ a < segBase n 37) := by
  have F := lay33_facts n
  obtain ⟨eS, bS⟩ := slot33_bounds n hk
  unfold build33Writes at h
  refine ⟨by omega, by omega, by omega, by omega, fun s hs hne ↦ ?_, by omega⟩
  obtain ⟨e', b'⟩ := slot33_bounds n hs
  rcases Nat.lt_or_gt_of_ne hne with lt | gt
  · have := lay31_ordSlot_le (n := n) lt
    omega
  · have := lay31_ordSlot_le (n := n) gt
    omega

public theorem build33_hits (n k : ℕ) :
    build33Writes n k convRCell74 ∧ build33Writes n k (bfsPrivate74 n) ∧
    (∀ i, i < n → build33Writes n k (cv33BaseVal n 0 + i) ∧
      build33Writes n k (cv33BaseVal n 1 + i)) ∧
    (∀ i, i < 2 * n → build33Writes n k (lay31OrdSlot n k + i)) := by
  have F := lay33_facts n
  have mb := bfs74_mailbox n
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  refine ⟨by unfold build33Writes convRCell74; omega, ?_, fun i hi ↦ ⟨?_, ?_⟩, fun i hi ↦ ?_⟩
  · unfold build33Writes; omega
  · unfold build33Writes cv33BaseVal; omega
  · unfold build33Writes cv33BaseVal; omega
  · unfold build33Writes; omega

public theorem slotBase74_range (d : Fin 10) :
    7 * seg n ≤ slotBase74 n d ∧ slotBase74 n d + seg n ≤ 28 * seg n := by
  have hd := d.isLt
  have e : slotBase74 n d = (13 + d.val) * seg n := by
    simp [slotBase74, regionBase, segBase, Region74.index]
  have h1 : (13 + d.val) * seg n = 13 * seg n + d.val * seg n := by ring
  have h2 : d.val * seg n ≤ 9 * seg n := Nat.mul_le_mul_right _ (by omega)
  omega

end Addr

section Keep

variable {n : ℕ}

public theorem rowList_keep_build {k : ℕ} (hk : k ≤ 180) {m m' : Mem (wordWidth 96 n)}
    (F : FrameOn (build33Writes n k) m m') (d : Fin 10) {rows : List (List (ℕ × ℕ))}
    (h : RowList74 m (slotBase74 n d) rows) (cells : rowListCells rows ≤ seg n) :
    RowList74 m' (slotBase74 n d) rows := by
  obtain ⟨l, u⟩ := slotBase74_range (n := n) d
  exact rowList_frame F h fun i h1 h2 w ↦ (build33_off hk w).2.2.1 ⟨by omega, by omega⟩

public theorem routeWords_keep_build {k : ℕ} (hk : k ≤ 180) {m m' : Mem (wordWidth 96 n)}
    (F : FrameOn (build33Writes n k) m m') {ctx : Section74Context n} {L : StaticData74 n}
    {j t : ℕ} {p : Fin L.count} (h : RouteWords33 ctx L j t p (lay33Route n) m) :
    RouteWords33 ctx L j t p (lay33Route n) m' := by
  have F' := lay33_facts n
  intro i hi
  have := i.isLt
  exact holds_frame F (h i hi) (by omega) fun w ↦ (build33_off hk w).2.2.2.1 ⟨by omega, by omega⟩

public theorem slotWords_keep_build {k s : ℕ} (hk : k ≤ 180) (hs : s ≤ 180) (hne : s ≠ k)
    {m m' : Mem (wordWidth 96 n)} (F : FrameOn (build33Writes n k) m m') {o : Fin n ≃ Fin n}
    (h : SlotWords33 m s o) : SlotWords33 m' s o :=
  h.frame hs F fun a l u w ↦ (build33_off hk w).2.2.2.2.1 s hs hne ⟨l, by omega⟩

public theorem orderWords_keep_build {k s : ℕ} (hk : k ≤ 180) (hs : s ≤ 180) (hne : s ≠ k)
    {m m' : Mem (wordWidth 96 n)} (F : FrameOn (build33Writes n k) m m') {o : Fin n ≃ Fin n}
    (h : OrderWords31 m (lay31OrdSlot n s) o) : OrderWords31 m' (lay31OrdSlot n s) o :=
  orderWords31_of_frame hs h F fun _ l u w ↦ (build33_off hk w).2.2.2.2.1 s hs hne ⟨l, u⟩

public theorem search_keep_build1 {m m' : Mem (wordWidth 96 n)}
    (F : FrameOn (build33Writes n slot33StageSrc) m m') {S : Fin n ≃ Fin n}
    (h : SlotWords33 m slot33StageDst S) : SlotWords33 m' slot33StageDst S :=
  slotWords_keep_build (by decide) (by decide) (by decide) F h

public theorem cell_keep_build {k : ℕ} (hk : k ≤ 180) {m m' : Mem (wordWidth 96 n)}
    (F : FrameOn (build33Writes n k) m m') {a x : ℕ} (h1 : 176 ≤ a) (h2 : a < 256)
    (h : Holds m a x) : Holds m' a x := by
  have F' := lay33_facts n
  exact holds_frame F h (by omega) fun w ↦ (build33_off hk w).1 ⟨h1, h2⟩

public theorem draws_keep_build {k : ℕ} (hk : k ≤ 180) {m m' : Mem (wordWidth 96 n)}
    (F : FrameOn (build33Writes n k) m m') {ctx : Section74Context n} {u : Draws33 ctx}
    (h : DrawsAt33 ctx u m) : DrawsAt33 ctx u m' :=
  h.of_frame F fun a l u w ↦ (draws33_keep n a l u).2.2.2.1 k hk w

public theorem keep33_of_off {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (K : Keep33 ctx L raw u j m) (F : FrameOn W m m') (st' : Static74 m' ctx L)
    (hdir : ∀ a, 211 ≤ a → a < 221 → ¬ W a)
    (hord : ∀ s a, GlobalSlot33 s → lay31OrdSlot n s ≤ a → a < lay31OrdSlot n s + 2 * n → ¬ W a)
    (hrep : ∀ a, segBase n 30 ≤ a → a < repIdBase31 n 73 → ¬ W a)
    (hpos : ∀ a, segBase n 32 ≤ a → a < segBase n 33 → ¬ W a)
    (hsel : ∀ a, lay33KW n ≤ a → a < lay33BW n + n → ¬ W a) : Keep33 ctx L raw u j m' := by
  have Fa := lay33_facts n
  have hbig := word_big n
  have σ36 := K.static.sigma_eq
  have ow : ∀ {o : Ord33} {ord : Fin n ≃ Fin n}, o.Legal →
      OrderWords31 m (lay33Ord n o) ord → OrderWords31 m' (lay33Ord n o) ord := by
    intro o ord ho h
    have g := ord33Slot_global ho
    obtain ⟨h180, -⟩ := globalSlot33_facts g
    exact orderWords31_of_frame h180 h F fun a l u ↦ hord _ a g l u
  obtain ⟨op, ot⟩ := K.orders
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  refine ⟨st', K.dir.of_same (F.same fun i l u ↦ hdir i l u) le_rfl le_rfl (by omega),
    ⟨ow trivial op, fun t ↦ ?_⟩, ⟨RepReady31.of_frame σ36.le K.reps.1 F hrep,
      repWords33_frame (by omega) K.reps.2 F hrep⟩, ty31_clean K.posClean (F.same hpos),
    ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have ht := t.isLt
    obtain ⟨hS, hC, hH⟩ := ot t
    exact ⟨ow ⟨by omega, by omega⟩ hS, ow ⟨by omega, by omega⟩ hC,
      fun hp ↦ ow ⟨by omega, by omega⟩ (hH hp)⟩
  · have := i.isLt
    exact holds_frame F (K.sel.1 i) (by omega) (hsel _ (by omega) (by omega))
  · have := i.isLt
    exact holds_frame F (K.sel.2 i) (by omega) (hsel _ (by omega) (by omega))

public theorem keep33_build {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {k : ℕ} (hk : k ≤ 180)
    (hg : ¬ GlobalSlot33 k) (K : Keep33 ctx L raw u j m) (F : FrameOn (build33Writes n k) m m')
    (st' : Static74 m' ctx L) : Keep33 ctx L raw u j m' := by
  have Fa := lay33_facts n
  have top := repIdTop31 n
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  refine keep33_of_off K F st' (fun a l u w ↦ (build33_off hk w).1 ⟨by omega, by omega⟩)
    (fun s a gs l u w ↦ ?_) (fun a l u w ↦ (build33_off hk w).2.2.2.2.2 ⟨l, by omega⟩)
    (fun a l u w ↦ (build33_off hk w).2.2.2.2.2 ⟨by omega, by omega⟩)
    (fun a l u w ↦ (build33_off hk w).2.2.2.1 ⟨by unfold lay33KW at l; omega, by omega⟩)
  exact (build33_off hk w).2.2.2.2.1 s (globalSlot33_facts gs).1 (fun e ↦ hg (e ▸ gs)) ⟨l, u⟩

public theorem sparseReady_keep_build {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx} {j : ℕ}
    {m m' : Mem (wordWidth 96 n)} {k : ℕ} (hk : k ≤ 180)
    (hne : ∀ τ, 2 ≤ τ → τ ≤ 36 → k ≠ sparseSlot36 τ) (σ36 : ctx.σ = 36)
    (h : SparseOrdersReady36 ctx L padS u j m) (F : FrameOn (build33Writes n k) m m') :
    SparseOrdersReady36 ctx L padS u j m' := by
  intro t ht
  have := t.isLt
  obtain ⟨-, h108, -⟩ := sparseSlot36_facts (n := n) (τ := (t : ℕ) + 1) (by omega) (by omega)
  exact orderWords_keep_build hk (by omega) (fun e ↦ hne _ (by omega) (by omega) e.symm) F (h t ht)

end Keep

section ReadyW

variable {n : ℕ}

public theorem build33_ready_regions (n k : ℕ) (hk : k ≤ 180) :
    (∀ a, build33Writes n k a →
      ¬ (low74Dir ≤ a ∧ a < cstackBase) ∧
      ¬ (regionBase n .input ≤ a ∧ a < regionBase n .table) ∧
      ¬ (regionBase n .staticData ≤ a ∧ a < regionBase n .bfsWork)) ∧
    build33Writes n k (bfsPrivate74 n) ∧ bfsPrivate74 n < regionBase n .bfsWork + seg n := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have mb := bfs74_mailbox n
  refine ⟨fun a w ↦ ?_, (build33_hits n k).2.1, mb.2.2.2.2⟩
  have o := build33_off hk w
  unfold low74Dir cstackBase
  omega

public theorem ready_of_frame36
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (r : Ready n ctx m) (F : FrameOn W m m')
    (hW : ∀ a, W a → type33Writes n a ∨ sample36Writes n a) : Ready n ctx m' := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have mb := bfs74_mailbox n
  have Fa := lay33_facts n
  have sF := lay36Sample_facts n
  have off : ∀ a, (192 ≤ a ∧ a < 256) ∨ (seg n ≤ a ∧ a < 5 * seg n) → ¬ W a := fun a ha w ↦ by
    rcases hW a w with h | h
    · have := type33W_num n a h; omega
    · unfold sample36Writes at h; omega
  refine hbfs.ready_frame ctx m m' r (F.same fun i l u ↦ off i ?_) (F.same fun i l u ↦ off i ?_)
    (F.same fun i l u ↦ off i ?_) (F.same fun i l u ↦ off i ?_)
  all_goals (try simp only [low74Dir, cstackBase] at l u)
  all_goals omega

@[expose] public def type36Writes (n a : ℕ) : Prop :=
  type33Writes n a ∨ build33Writes n slot33StageSrc a ∨ sample36Writes n a

public theorem type36Writes_sub_round31 (n a : ℕ) (h : type36Writes n a) : round31Writes n a := by
  obtain ⟨-, b, -, -, -, -, ty, -⟩ := writes33_sub_round31 n a
  have sF := lay36Sample_facts n
  have Fa := lay33_facts n
  rcases h with h | h | h
  · exact ty h
  · exact b _ (by decide) h
  · unfold sample36Writes at h
    unfold round31Writes
    omega

public theorem type36Writes_hits_ready (n j : ℕ) :
    type36Writes n (bfsPrivate74 n) ∧ ¬ (∀ a, type36Writes n a → rdWL33 n j a) := by
  have h : type36Writes n (bfsPrivate74 n) := Or.inr (Or.inl (build33_hits n _).2.1)
  refine ⟨h, fun hsub ↦ ?_⟩
  have o := (rdWL33_off (hsub _ h)).2.2.1
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have mb := bfs74_mailbox n
  omega

public structure Cur36 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (m : Mem (wordWidth 96 n)) : Prop where
  ready : Ready n ctx m
  keep : Keep33 ctx L raw u j m
  sparse : SparseOrdersReady36 ctx L padS u j m
  draws : DrawsAt33 ctx u m

public theorem Cur36.orders {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} (c : Cur36 Ready ctx L raw padS u j m) :
    OrdersReady36 ctx L padS u j m :=
  ⟨c.keep.orders, c.sparse⟩

public theorem slot_off_type33 {s a : ℕ} (h74 : 3 ≤ s) (hs : s ≤ 180) (l : lay31OrdSlot n s ≤ a)
    (u : a < lay31OrdSlot n s + 2 * n) : ¬ type33Writes n a := fun w ↦ by
  have Fa := lay33_facts n
  have top := repIdTop31 n
  obtain ⟨e, b⟩ := slot33_bounds n hs
  have : 3 * (2 * n) ≤ s * (2 * n) := Nat.mul_le_mul_right _ h74
  have := type33W_num n a w
  omega

public theorem cur36_type33_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} (c : Cur36 Ready ctx L raw padS u j m)
    (F : FrameOn (type33Writes n) m m') (st' : Static74 m' ctx L)
    (cl' : CleanWords (lay31Pos n) n n m') : Cur36 Ready ctx L raw padS u j m' := by
  have σ36 := c.keep.static.sigma_eq
  refine ⟨ready_of_frame36 hbfs c.ready F fun a h ↦ Or.inl h, keep33_frame c.keep F st' cl',
    fun t ht ↦ ?_, c.draws.of_frame F fun a l u w ↦ (draws33_keep n a l u).2.2.2.2.2.2.2.2.1 w⟩
  have := t.isLt
  obtain ⟨h74, h108, -⟩ := sparseSlot36_facts (n := n) (τ := (t : ℕ) + 1) (by omega) (by omega)
  exact orderWords31_of_frame (by omega) (c.sparse t ht) F fun a l u ↦
    slot_off_type33 (by omega) (by omega) l u

public theorem cur36_sample_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} (c : Cur36 Ready ctx L raw padS u j m)
    (F : FrameOn (sample36Writes n) m m') : Cur36 Ready ctx L raw padS u j m' := by
  have σ36 := c.keep.static.sigma_eq
  have Fa := lay33_facts n
  have sF := lay36Sample_facts n
  have top := repIdTop31 n
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  have eL := (static74_bases n).2.2.2.2
  have st' : Static74 m' ctx L := go31_static_of_frame c.keep.static (F.mono fun a h ↦ by
    unfold sample36Writes at h; omega)
  have slotOff : ∀ s a, s ≤ 180 → lay31OrdSlot n s ≤ a → a < lay31OrdSlot n s + 2 * n →
      ¬ sample36Writes n a := fun s a hs l u w ↦ by
    obtain ⟨e, b⟩ := slot33_bounds n hs
    unfold sample36Writes at w
    omega
  refine ⟨ready_of_frame36 hbfs c.ready F fun a h ↦ Or.inr h,
    keep33_of_off c.keep F st' (fun a l u w ↦ by unfold sample36Writes at w; omega)
      (fun s a gs l u ↦ slotOff s a (globalSlot33_facts gs).1 l u)
      (fun a l u w ↦ by unfold sample36Writes at w; omega)
      (fun a l u w ↦ by unfold sample36Writes at w; omega)
      (fun a l u w ↦ by unfold sample36Writes lay36Sample at w; omega),
    fun t ht ↦ ?_, c.draws.of_frame F fun a l u w ↦ by unfold sample36Writes at w; omega⟩
  have := t.isLt
  obtain ⟨-, h108, -⟩ := sparseSlot36_facts (n := n) (τ := (t : ℕ) + 1) (by omega) (by omega)
  exact orderWords31_of_frame (by omega) (c.sparse t ht) F fun a l u ↦
    slotOff _ a (by omega) l u

end ReadyW

section Dense

variable {n : ℕ}

set_option maxHeartbeats 4000000 in

public theorem dense36Call_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} (cur : Cur36 Ready ctx L raw padS u j m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 ctx j < 2 ^ wordWidth 96 n) (t : Fin ctx.σ)
    (g : Fin L.G) (hI : (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g).Nonempty)
    (hK : (denseSample36 L (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g) hI u ctx.Δ ++
      padD j g u).length ≤ n)
    (sample : SampleAt36 n (lay36Sample n) _ (denseW36 ctx L Ps padD u j t g hI) m)
    {cB cK : ℕ} (hcB : 176 ≤ cB ∧ cB < 256) (hcK : 176 ≤ cK ∧ cK < 256)
    (cb : Holds m cB (lay36Sample n))
    (ck : Holds m cK (denseSample36 L (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g) hI u
      ctx.Δ ++ padD j g u).length) :
    MemSpec (ord36Call bfs (symPar33 (.auxiliary t)) slot33StageSrc cB cK) m fun c m' ↦
      BatchOrderReady36 ctx L Ps padS padD u j t (some g) m' ∧
      Cur36 Ready ctx L raw padS u j m' ∧
      SampleAt36 n (lay36Sample n) _ (denseW36 ctx L Ps padD u j t g hI) m' ∧
      (∀ (d : Fin 10) (rows : List (List (ℕ × ℕ))), rowListCells rows ≤ seg n →
        RowList74 m (slotBase74 n d) rows → RowList74 m' (slotBase74 n d) rows) ∧
      (∀ (t' : ℕ) (p : Fin L.count), RouteWords33 ctx L j t' p (lay33Route n) m →
        RouteWords33 ctx L j t' p (lay33Route n) m') ∧
      (∀ (s : ℕ) (o : Fin n ≃ Fin n), s ≤ 180 → s ≠ slot33StageSrc → SlotWords33 m s o →
        SlotWords33 m' s o) ∧
      (∀ a x, 176 ≤ a → a < 256 → Holds m a x → Holds m' a x) ∧
      FrameOn (build33Writes n slot33StageSrc) m m' ∧
      c ≤ ordCost33 T n (denseSample36 L (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g) hI u
        ctx.Δ ++ padD j g u).length + 320 := by
  have h1 : slot33StageSrc ≤ 180 := by decide
  have hg1 : ¬ GlobalSlot33 slot33StageSrc := by unfold GlobalSlot33 slot33StageSrc; omega
  refine MemSpec.mono (ord36Call_spec hbfs cur.keep.static cur.keep.dir cur.ready jc
    (.auxiliary t) rfl h1 _ sample (lay36Sample_off hK h1) hd hcB hcK cb ck) ?_
  rintro c m' ⟨ow, st', rd', sm', F, hc⟩
  refine ⟨?_, ⟨rd', keep33_build h1 hg1 cur.keep F st',
      sparseReady_keep_build h1 (fun τ _ _ ↦ by unfold sparseSlot36 slot33StageSrc; omega)
        cur.keep.static.sigma_eq cur.sparse F, draws_keep_build h1 F cur.draws⟩,
    sm', fun d rows cells h ↦ rowList_keep_build h1 F d h cells,
    fun t' p h ↦ routeWords_keep_build h1 F h,
    fun s o hs hne h ↦ slotWords_keep_build h1 hs hne F h,
    fun a x l u h ↦ cell_keep_build h1 F l u h, F, hc⟩
  unfold BatchOrderReady36
  rw [pi36_some ctx L Ps padS padD u j t g hI]
  exact slotWords33_of_orderWords ow

set_option maxHeartbeats 4000000 in

public theorem sparseReady36_build
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} (rd : Ready n ctx m)
    (K : Keep33 ctx L raw u j m) (dw : DrawsAt33 ctx u m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 ctx j < 2 ^ wordWidth 96 n) (t : Fin ctx.σ)
    (ht : 0 < (t : ℕ)) (hK : (sparseSample36 L ctx.Δ u ++ padS j u).length ≤ n)
    (sample : SampleAt36 n (lay36Sample n) _ (sparseW36 ctx L padS u j) m)
    {cB cK : ℕ} (hcB : 176 ≤ cB ∧ cB < 256) (hcK : 176 ≤ cK ∧ cK < 256)
    (cb : Holds m cB (lay36Sample n))
    (ck : Holds m cK (sparseSample36 L ctx.Δ u ++ padS j u).length) :
    MemSpec (ord36Call bfs (symPar33 (.auxiliary t)) (sparseSlot36 ((t : ℕ) + 1)) cB cK) m
      fun c m' ↦
      OrderWords31 m' (lay31OrdSlot n (sparseSlot36 ((t : ℕ) + 1)))
        (sparseOrd36 ctx L ctx.Δ t j u (padS j u)) ∧
      Ready n ctx m' ∧ Keep33 ctx L raw u j m' ∧ DrawsAt33 ctx u m' ∧
      (∀ t' : Fin ctx.σ, 0 < (t' : ℕ) → t' ≠ t →
        OrderWords31 m (lay31OrdSlot n (sparseSlot36 ((t' : ℕ) + 1)))
          (sparseOrd36 ctx L ctx.Δ t' j u (padS j u)) →
        OrderWords31 m' (lay31OrdSlot n (sparseSlot36 ((t' : ℕ) + 1)))
          (sparseOrd36 ctx L ctx.Δ t' j u (padS j u))) ∧
      FrameOn (build33Writes n (sparseSlot36 ((t : ℕ) + 1))) m m' ∧
      c ≤ ordCost33 T n (sparseSample36 L ctx.Δ u ++ padS j u).length + 320 := by
  have σ36 := K.static.sigma_eq
  have htl := t.isLt
  obtain ⟨h74, h108, hg, -⟩ := sparseSlot36_facts (n := n) (τ := (t : ℕ) + 1) (by omega)
    (by omega)
  have hk : sparseSlot36 ((t : ℕ) + 1) ≤ 180 := by omega
  refine MemSpec.mono (ord36Call_spec hbfs K.static K.dir rd jc (.auxiliary t) rfl hk _ sample
    (lay36Sample_off hK hk) hd hcB hcK cb ck) ?_
  rintro c m' ⟨ow, st', rd', -, F, hc⟩
  refine ⟨ow, rd', keep33_build hk hg K F st', draws_keep_build hk F dw,
    fun t' ht' hne h ↦ ?_, F, hc⟩
  have := t'.isLt
  obtain ⟨-, h108', -⟩ := sparseSlot36_facts (n := n) (τ := (t' : ℕ) + 1) (by omega) (by omega)
  refine orderWords_keep_build hk (by omega) (fun e ↦ hne ?_) F h
  apply Fin.ext
  unfold sparseSlot36 at e
  omega

public theorem batchReady36_sparse {ctx : Section74Context n} {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx} {j : ℕ}
    {m : Mem (wordWidth 96 n)} (t : Fin ctx.σ) (ht : 0 < (t : ℕ)) (σ36 : ctx.σ = 36)
    (sp : SparseOrdersReady36 ctx L padS u j m) (dx : Dir31Extra m n) (c193 : Holds m 193 n)
    (c182 : Holds m 182 ((t : ℕ) + 1)) :
    MemSpec (stage33Copy 72 slot33StageSrc) m fun k m' ↦
      BatchOrderReady36 ctx L Ps padS padD u j t none m' ∧
      FrameOn (fun a ↦ (140 ≤ a ∧ a < 151) ∨
        (lay31OrdSlot n slot33StageSrc ≤ a ∧ a < lay31OrdSlot n slot33StageSrc + n)) m m' ∧
      k ≤ 36 * n + 60 := by
  have := t.isLt
  exact stage33Copy_spec (by omega) (by unfold slot33StageSrc; omega)
    (by unfold slot33StageSrc; omega) dx c193 c182 (slotWords33_of_orderWords (sp t ht))

end Dense

end BeyondImp036OrdBuild

#print axioms BeyondImp036OrdBuild.SampleAt36.of_frame
#print axioms BeyondImp036OrdBuild.SampleAt36.fits
#print axioms BeyondImp036OrdBuild.drawsAt33_sample
#print axioms BeyondImp036OrdBuild.sample_drawsAt33
#print axioms BeyondImp036OrdBuild.lay36Sample_facts
#print axioms BeyondImp036OrdBuild.lay36Sample_off
#print axioms BeyondImp036OrdBuild.symCells36_draws
#print axioms BeyondImp036OrdBuild.SymCells36.of_frame
#print axioms BeyondImp036OrdBuild.SymCells36.of_frame'
#print axioms BeyondImp036OrdBuild.sym36_spec
#print axioms BeyondImp036OrdBuild.ord36Body_spec
#print axioms BeyondImp036OrdBuild.ord36_spec
#print axioms BeyondImp036OrdBuild.ord33_spec_of_ord36
#print axioms BeyondImp036OrdBuild.os36Patch_spec
#print axioms BeyondImp036OrdBuild.ord36Call_spec
#print axioms BeyondImp036OrdBuild.sparseSlot36_facts
#print axioms BeyondImp036OrdBuild.pi36_none
#print axioms BeyondImp036OrdBuild.pi36_some
#print axioms BeyondImp036OrdBuild.slotWords33_of_orderWords
#print axioms BeyondImp036OrdBuild.build33_off
#print axioms BeyondImp036OrdBuild.build33_hits
#print axioms BeyondImp036OrdBuild.slotBase74_range
#print axioms BeyondImp036OrdBuild.rowList_keep_build
#print axioms BeyondImp036OrdBuild.routeWords_keep_build
#print axioms BeyondImp036OrdBuild.slotWords_keep_build
#print axioms BeyondImp036OrdBuild.orderWords_keep_build
#print axioms BeyondImp036OrdBuild.search_keep_build1
#print axioms BeyondImp036OrdBuild.cell_keep_build
#print axioms BeyondImp036OrdBuild.draws_keep_build
#print axioms BeyondImp036OrdBuild.keep33_of_off
#print axioms BeyondImp036OrdBuild.keep33_build
#print axioms BeyondImp036OrdBuild.sparseReady_keep_build
#print axioms BeyondImp036OrdBuild.build33_ready_regions
#print axioms BeyondImp036OrdBuild.ready_of_frame36
#print axioms BeyondImp036OrdBuild.type36Writes_sub_round31
#print axioms BeyondImp036OrdBuild.type36Writes_hits_ready
#print axioms BeyondImp036OrdBuild.Cur36.orders
#print axioms BeyondImp036OrdBuild.slot_off_type33
#print axioms BeyondImp036OrdBuild.cur36_type33_frame
#print axioms BeyondImp036OrdBuild.cur36_sample_frame
#print axioms BeyondImp036OrdBuild.dense36Call_safe
#print axioms BeyondImp036OrdBuild.sparseReady36_build
#print axioms BeyondImp036OrdBuild.batchReady36_sparse
