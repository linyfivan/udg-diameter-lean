module

public import BeyondImp033SpecAudit

set_option linter.unusedSectionVars false

namespace BeyondImp033Selw

open BaselineAudit ImproveAudit UDG.Ram BeyondImp033Layout BeyondImp033Classify
  BeyondImp033Spec

section Prog

@[expose] public def sw33Init : Stmt :=
  .seq (addConstCell 40 227 16) (.seq (addConstCell 49 193 1) (.seq (bumpCell 41 40 49 2)
  (.seq (bumpCell 42 40 49 3) (.seq (bumpCell 43 212 193 4) (.seq (addConstCell 43 43 64)
  (.seq (bumpCell 44 43 193 1) (.seq (copyWordCell 193 45) (storeConstCell 0 46))))))))

@[expose] public def sw33Body : Stmt :=
  .seq (derefWordCell 42 0 47) (.seq (bumpCell 48 40 47 1) (.seq (derefWordCell 48 0 49)
  (.seq (addConstCell 49 49 1) (.seq (storeWordDeref 49 43 0) (.seq (bumpCell 48 41 47 1)
  (.seq (derefWordCell 48 0 49) (.seq (wordOpCells .lt 47 46 49) (.seq (storeWordDeref 47 44 0)
  (.seq (addConstCell 42 42 1) (.seq (addConstCell 43 43 1) (.seq (addConstCell 44 44 1)
    (subConstCell 45 45 1))))))))))))

@[expose] public def selw33Fill : Stmt :=
  .seq sw33Init (whileCell 45 sw33Body)

@[expose] public def selw33Writes (n a : ℕ) : Prop :=
  (40 ≤ a ∧ a < 50) ∨ (lay33KW n ≤ a ∧ a < lay33KW n + n) ∨ (lay33BW n ≤ a ∧ a < lay33BW n + n)

end Prog

section Loop

variable {n : ℕ}

@[expose] public def Sw33Inv (kb bb mb KW : ℕ) (mem : Fin n → Fin n) (kd bdx : Fin n → ℕ)
    (m₀ : Mem (wordWidth 96 n)) (r : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  r ≤ n ∧ Holds m 45 r ∧ Holds m 40 kb ∧ Holds m 41 bb ∧ Holds m 46 0 ∧
  Holds m 42 (mb + (n - r)) ∧ Holds m 43 (KW + (n - r)) ∧ Holds m 44 (KW + n + (n - r)) ∧
  (∀ k : Fin n, (k : ℕ) < n - r → Holds m (KW + k) (kd (mem k) + 1) ∧
    Holds m (KW + n + k) (if 0 < bdx (mem k) then 1 else 0)) ∧
  FrameOn (fun a ↦ (40 ≤ a ∧ a < 50) ∨ (KW ≤ a ∧ a < KW + 2 * n)) m₀ m

public theorem sw33Body_spec {kb bb mb KW : ℕ} {mem : Fin n → Fin n} {kd bdx : Fin n → ℕ}
    {m₀ m : Mem (wordWidth 96 n)} {r : ℕ}
    (hm : ∀ i : Fin n, Holds m₀ (mb + i) (mem i)) (hk : ∀ v : Fin n, Holds m₀ (kb + v) (kd v))
    (hb : ∀ v : Fin n, Holds m₀ (bb + v) (bdx v)) (hbx : ∀ v : Fin n, bdx v ≤ n)
    (b1 : 256 ≤ kb) (b2 : 256 ≤ bb) (b3 : 256 ≤ mb)
    (e1 : kb + n ≤ KW) (e2 : bb + n ≤ KW) (e3 : mb + n ≤ KW)
    (fit : KW + 2 * n < 2 ^ wordWidth 96 n)
    (inv : Sw33Inv kb bb mb KW mem kd bdx m₀ (r + 1) m) :
    MemSpec sw33Body m fun k m' ↦ Sw33Inv kb bb mb KW mem kd bdx m₀ r m' ∧ k ≤ 88 := by
  obtain ⟨hr, c45, c40, c41, c46, c42, c43, c44, words, F⟩ := inv
  have hbig := word_big n
  set i := n - (r + 1) with hidef
  have hin : i < n := by omega
  set ii : Fin n := ⟨i, hin⟩ with hiidef
  set v : Fin n := mem ii with hvdef
  have hv := v.isLt
  have hbv := hbx v
  have mi := holds_frame F (hm ii) (by simp only [ii]; omega) (by simp only [ii]; omega)
  have kv := holds_frame F (hk v) (by omega) (by omega)
  have bv := holds_frame F (hb v) (by omega) (by omega)
  simp only [ii] at mi
  unfold Holds at c45 c40 c41 c46 c42 c43 c44 mi kv bv
  unfold sw33Body
  mstep derefWordCell_spec (off := 0) (dst := 47) (p := mb + i) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 48) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := 49) (p := kb + (v : ℕ)) (by cell_read)
    (by cell_read)
  mstep addConstCell_spec (dst := 49) (k := 1) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := KW + i) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 48) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := 49) (p := bb + (v : ℕ)) (by cell_read)
    (by cell_read)
  mstep wordOpCells_spec (dst := 47) (by cell_read) (by cell_read)
    (eval_lt_ofNat (a := 0) (b := bdx v) (by omega) (by omega))
  mstep storeWordDeref_spec (off := 0) (p := KW + n + i) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 42) (k := 1) (by cell_read)
  mstep addConstCell_spec (dst := 43) (k := 1) (by cell_read)
  mstep addConstCell_spec (dst := 44) (k := 1) (by cell_read)
  refine MemSpec.mono (subConstCell_spec (dst := 45) (k := 1) (by cell_read)) ?_
  intro c m' h
  obtain ⟨hc, hm'⟩ := h
  subst hc
  have e42 : mb + i + 1 = mb + (n - r) := by omega
  have e43 : KW + i + 1 = KW + (n - r) := by omega
  have e44 : KW + n + i + 1 = KW + n + (n - r) := by omega
  refine ⟨⟨by omega, by rw [hm']; cell_read [Holds, Nat.add_sub_cancel],
    by rw [hm']; cell_read [Holds], by rw [hm']; cell_read [Holds],
    by rw [hm']; cell_read [Holds],
    by rw [hm']; unfold Holds; rw [← e42]; cell_read,
    by rw [hm']; unfold Holds; rw [← e43]; cell_read,
    by rw [hm']; unfold Holds; rw [← e44]; cell_read, fun k hk' ↦ ?_, ?_⟩, by omega⟩
  · rw [hm']
    unfold Holds
    by_cases hlt : (k : ℕ) < i
    · obtain ⟨w1, w2⟩ := words k (by omega)
      unfold Holds at w1 w2
      have kl := k.isLt
      constructor
      · simp (disch := omega) only [cellUpdate_other]
        exact w1
      · simp (disch := omega) only [cellUpdate_other]
        exact w2
    · have ek : k = ii := Fin.ext (by simp only [ii]; omega)
      have ek' : (k : ℕ) = i := by omega
      subst ek
      rw [ek']
      constructor
      · simp (disch := omega) only [cellUpdate_other, cellUpdate_same, Nat.add_zero]; rfl
      · simp (disch := omega) only [cellUpdate_other, cellUpdate_same, Nat.add_zero]; rfl
  · intro a ha hW
    rw [hm']
    simp (disch := omega) only [cellUpdate_other]
    exact F a ha hW

public theorem sw33Loop_spec {kb bb mb KW : ℕ} {mem : Fin n → Fin n} {kd bdx : Fin n → ℕ}
    {m₀ : Mem (wordWidth 96 n)}
    (hm : ∀ i : Fin n, Holds m₀ (mb + i) (mem i)) (hk : ∀ v : Fin n, Holds m₀ (kb + v) (kd v))
    (hb : ∀ v : Fin n, Holds m₀ (bb + v) (bdx v)) (hbx : ∀ v : Fin n, bdx v ≤ n)
    (b1 : 256 ≤ kb) (b2 : 256 ≤ bb) (b3 : 256 ≤ mb)
    (e1 : kb + n ≤ KW) (e2 : bb + n ≤ KW) (e3 : mb + n ≤ KW)
    (fit : KW + 2 * n < 2 ^ wordWidth 96 n)
    (c45 : Holds m₀ 45 n) (c40 : Holds m₀ 40 kb) (c41 : Holds m₀ 41 bb) (c46 : Holds m₀ 46 0)
    (c42 : Holds m₀ 42 mb) (c43 : Holds m₀ 43 KW) (c44 : Holds m₀ 44 (KW + n)) :
    MemSpec (whileCell 45 sw33Body) m₀ fun k m' ↦
      (∀ k : Fin n, Holds m' (KW + k) (kd (mem k) + 1) ∧
        Holds m' (KW + n + k) (if 0 < bdx (mem k) then 1 else 0)) ∧
      FrameOn (fun a ↦ (40 ≤ a ∧ a < 50) ∨ (KW ≤ a ∧ a < KW + 2 * n)) m₀ m' ∧
      k ≤ 92 * n + 3 := by
  have hbig := word_big n
  refine MemSpec.mono (MemSpec.countdown_const (c := 88)
    (Sw33Inv kb bb mb KW mem kd bdx m₀) (by omega)
    (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ sw33Body_spec hm hk hb hbx b1 b2 b3 e1 e2 e3 fit h) (N := n) ?_) ?_
  · refine ⟨le_rfl, c45, c40, c41, c46, ?_, ?_, ?_, fun k hk' ↦ by omega, fun _ _ _ ↦ rfl⟩
    · rw [Nat.sub_self, Nat.add_zero]; exact c42
    · rw [Nat.sub_self, Nat.add_zero]; exact c43
    · rw [Nat.sub_self, Nat.add_zero]; exact c44
  · rintro k m' ⟨⟨-, -, -, -, -, -, -, -, words, F⟩, hk'⟩
    exact ⟨fun k' ↦ words k' (by have := k'.isLt; omega), F, by omega⟩

end Loop

section Spec

variable {n : ℕ}

public theorem selw33_addr (n : ℕ) :
    lay33KW n = 28 * seg n + 4 * n + 64 ∧ lay33BW n = lay33KW n + n ∧
    lay33BW n + n ≤ 29 * seg n ∧ 512 * n + 1024 ≤ seg n ∧ 37 * seg n < 2 ^ wordWidth 96 n := by
  have F := lay33_facts n
  unfold lay33KW lay33BW
  omega

public theorem selw33Fill_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dx : Dir31Extra m n) :
    MemSpec selw33Fill m fun k m' ↦
      SelW33 ctx L m' ∧ Static74 m' ctx L ∧ Dir31Extra m' n ∧
      FrameOn (selw33Writes n) m m' ∧ k ≤ 92 * (n + 1) := by
  obtain ⟨eKW, eBW, tBW, hseg, big⟩ := selw33_addr n
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have F := lay33_facts n
  have hbig := word_big n
  obtain ⟨-, cB, -⟩ := st.sizes
  obtain ⟨dN0, -, -, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dS : Holds m 227 (regionBase n .staticData) := dB .staticData
  have dO' : Holds m 212 (lay31OrdRec n) := dx.2.1
  have eOR : lay31OrdRec n = 28 * seg n := rfl
  unfold Holds at dN dS dO'

  unfold selw33Fill
  refine MemSpec.bind (Q₁ := fun k m₁ ↦ Holds m₁ 45 n ∧
      Holds m₁ 40 (regionBase n .staticData + stVec n 0) ∧
      Holds m₁ 41 (regionBase n .staticData + stVec n 2) ∧ Holds m₁ 46 0 ∧
      Holds m₁ 42 (regionBase n .staticData + stVec n 3) ∧ Holds m₁ 43 (lay33KW n) ∧
      Holds m₁ 44 (lay33KW n + n) ∧ FrameOn (fun a ↦ 40 ≤ a ∧ a < 50) m m₁ ∧ k ≤ 63) ?_ ?_
  · unfold sw33Init
    mstep addConstCell_spec (dst := 40) (k := 16) (by cell_read)
    mstep addConstCell_spec (dst := 49) (k := 1) (by cell_read)
    mstep bumpCell_spec (mult := 2) (dst := 41) (by cell_read) (by cell_read)
    mstep bumpCell_spec (mult := 3) (dst := 42) (by cell_read) (by cell_read)
    mstep bumpCell_spec (mult := 4) (dst := 43) (by cell_read) (by cell_read)
    mstep addConstCell_spec (dst := 43) (k := 64) (by cell_read)
    mstep bumpCell_spec (mult := 1) (dst := 44) (by cell_read) (by cell_read)
    mstep copyWordCell_spec (dst := 45) (by cell_read)
    mlast storeConstCell_spec (k := 0) (dst := 46)
    have e0 : regionBase n .staticData + 16 = regionBase n .staticData + stVec n 0 := by
      unfold stVec; ring
    have e2 : regionBase n .staticData + 16 + 2 * (n + 1) =
        regionBase n .staticData + stVec n 2 := by unfold stVec; ring
    have e3 : regionBase n .staticData + 16 + 3 * (n + 1) =
        regionBase n .staticData + stVec n 3 := by unfold stVec; ring
    have eK : lay31OrdRec n + 4 * n + 64 = lay33KW n := by omega
    refine ⟨by cell_read [Holds], by rw [← e0]; cell_read [Holds], by rw [← e2]; cell_read [Holds],
      by cell_read [Holds], by rw [← e3]; cell_read [Holds], by rw [← eK]; cell_read [Holds],
      by rw [← eK]; cell_read [Holds], by vr_frame, by omega⟩
  rintro k₁ m₁ ⟨c45, c40, c41, c46, c42, c43, c44, F₁, hk₁⟩

  have off1 : ∀ a, 256 ≤ a → ¬ (40 ≤ a ∧ a < 50) := fun a h w ↦ by omega
  have hst : ∀ q, q ≤ 4 * (n + 1) + n → regionBase n .staticData + 16 + q < 4 * seg n := by
    intro q hq; rw [eS]; omega
  have sv : ∀ q, stVec n q = 16 + q * (n + 1) := fun q ↦ rfl
  have hm : ∀ i : Fin n, Holds m₁ (regionBase n .staticData + stVec n 3 + i) (L.member i) :=
    fun i ↦ holds_frame F₁ (st.member i) (by rw [eS, sv]; have := i.isLt; omega)
      (off1 _ (by rw [eS, sv]; omega))
  have hk : ∀ v : Fin n, Holds m₁ (regionBase n .staticData + stVec n 0 + v) (ctx.kind v) :=
    fun v ↦ holds_frame F₁ (st.kind v) (by rw [eS, sv]; have := v.isLt; omega)
      (off1 _ (by rw [eS, sv]; omega))
  have hb : ∀ v : Fin n, Holds m₁ (regionBase n .staticData + stVec n 2 + v) (L.bdIndexSucc v) :=
    fun v ↦ holds_frame F₁ (st.bdIdx v) (by rw [eS, sv]; have := v.isLt; omega)
      (off1 _ (by rw [eS, sv]; omega))
  have hbx : ∀ v : Fin n, L.bdIndexSucc v ≤ n := fun v ↦ (bdIndexSucc_le74 L v).trans cB
  have s0 := sv 0
  have s2 := sv 2
  have s3 := sv 3
  refine MemSpec.mono (sw33Loop_spec (mem := L.member) hm hk hb hbx (by rw [eS, s0]; omega)
    (by rw [eS, s2]; omega) (by rw [eS, s3]; omega) (by rw [eS, s0]; omega)
    (by rw [eS, s2]; omega) (by rw [eS, s3]; omega) (by omega) c45 c40 c41 c46 c42 c43 c44) ?_
  rintro k₂ m₂ ⟨words, F₂, hk₂⟩
  have Fall : FrameOn (selw33Writes n) m m₂ :=
    (F₁.mono fun a h ↦ Or.inl h).trans (F₂.mono fun a h ↦ by omega)
  refine ⟨⟨fun i ↦ (words i).1, fun i ↦ ?_⟩, ?_, ?_, Fall, by omega⟩
  · have w := (words i).2
    rw [← eBW] at w
    have e : (0 < L.bdIndexSucc (L.member i)) = (L.member i ∈ L.bd) :=
      propext (StaticData74.bdIndexSucc_pos_iff L)
    simp only [e] at w
    exact w
  · have fitS : regionBase n .bfsWork ≤ 2 ^ wordWidth 96 n := by
      have := (static74_bases n).2.2.2.1; omega
    exact st.of_frameOn fitS Fall
      (fun i li ui ne w ↦ by unfold selw33Writes low74Dir cstackBase at *; omega)
      (fun i li ui w ↦ by
        obtain ⟨bI, bT, -⟩ := static74_bases n; unfold selw33Writes at w; omega)
      (fun i li ui w ↦ by
        have := (static74_bases n).2.2.2.1; unfold selw33Writes at w; omega)
  · exact Dir31Extra.of_same (lo := 50) (hi := 256) dx
      (Fall.same fun i li ui w ↦ by unfold selw33Writes at w; omega) (by omega) (by omega)
      (by omega)

end Spec

section Keep

variable {n : ℕ}

public theorem selW33_of_agree {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} (h : SelW33 ctx L m)
    (agree : ∀ a, (lay33KW n ≤ a ∧ a < lay33KW n + n) ∨ (lay33BW n ≤ a ∧ a < lay33BW n + n) →
      m' (BitVec.ofNat (wordWidth 96 n) a) = m (BitVec.ofNat (wordWidth 96 n) a)) :
    SelW33 ctx L m' :=
  ⟨fun i ↦ (agree _ (Or.inl ⟨by omega, by have := i.isLt; omega⟩)).trans (h.1 i),
    fun i ↦ (agree _ (Or.inr ⟨by omega, by have := i.isLt; omega⟩)).trans (h.2 i)⟩

public theorem selW33_of_frame {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : SelW33 ctx L m) (F : FrameOn W m m')
    (off : ∀ a, (lay33KW n ≤ a ∧ a < lay33KW n + n) ∨ (lay33BW n ≤ a ∧ a < lay33BW n + n) →
      ¬ W a) :
    SelW33 ctx L m' := by
  obtain ⟨-, eBW, tBW, -, big⟩ := selw33_addr n
  exact selW33_of_agree h fun a ha ↦ F a (by omega) (off a ha)

public theorem selW33_keep (n : ℕ) {a : ℕ}
    (h : (lay33KW n ≤ a ∧ a < lay33KW n + n) ∨ (lay33BW n ≤ a ∧ a < lay33BW n + n)) :
    (∀ dst, ¬ conv31Writes n dst a) ∧ ¬ type31Writes n a ∧
    (∀ j p c, p < seg n → ¬ piece31Writes n j p c a) ∧
    ¬ classify33Writes n (lay33Route n) a ∧ (∀ k, k ≤ 180 → ¬ build33Writes n k a) ∧
    ¬ symbol33Writes n a ∧ ¬ stage33Writes n a ∧ ¬ rep37Writes n a ∧ ¬ rp31LoopW n a ∧
    ¬ type33Writes n a ∧ (∀ j p c, p < seg n → ¬ piece33Writes n j p c a) ∧
    (∀ j p c, p < seg n → ¬ ImproveAudit.dr31LW n j p c a) ∧ ¬ handoff31W n a := by
  obtain ⟨eKW, eBW, tBW, hseg, big⟩ := selw33_addr n
  have F := lay33_facts n
  have top := repIdTop31 n
  have inR : 27 * seg n ≤ a ∧ a < repIdBase31 n 73 := by omega
  have pk : ∀ j p c, p < seg n → ¬ piece31Writes n j p c a := fun j p c hp ↦
    piece31Writes_keep n j p c a hp (by rw [show segBase n 27 = 27 * seg n from rfl]; omega)
  have ty : ¬ type31Writes n a := fun t ↦ pk 0 0 0 (lay31_seg_pos n)
    (type31Writes_sub_piece n 0 0 0 a t)
  have cls : ¬ classify33Writes n (lay33Route n) a := by unfold classify33Writes; omega
  have stg : ¬ stage33Writes n a := by
    unfold stage33Writes lay31OrdSlot slot33StageSrc slot33StageDst; omega
  refine ⟨fun dst c ↦ ty (conv31Writes_sub_type n dst a c), ty, pk, cls, fun k hk w ↦ ?_, ?_, stg,
    ?_, ?_, ?_, fun j p c hp w ↦ ?_, fun j p c hp w ↦ ?_, ?_⟩
  · obtain ⟨e, b⟩ := slot33_bounds n hk
    unfold build33Writes at w
    omega
  · unfold symbol33Writes; omega
  · unfold rep37Writes rp31W; omega
  · unfold rp31LoopW; omega
  · rintro (w | w | w)
    · exact ty w
    · exact cls w
    · exact stg w
  · rcases w with w | w | w
    · exact pk j p c hp w
    · exact cls w
    · exact stg w
  · have hb := bank74_index (j + 1)
    have hbank : regionBase n (bank74 (j + 1)) = (9 + (j + 1) % 2) * seg n := by
      unfold regionBase segBase; rw [hb]
    have : (9 + (j + 1) % 2) * seg n ≤ 10 * seg n := Nat.mul_le_mul_right _ (by omega)
    unfold ImproveAudit.dr31LW at w
    rw [hbank] at w
    omega
  · unfold handoff31W; omega

public theorem selW33_in_views31 (n a : ℕ) (h : selw33Writes n a) :
    views31Writes n a ∧ round31Writes n a := by
  obtain ⟨eKW, eBW, tBW, hseg, big⟩ := selw33_addr n
  have F := lay33_facts n
  unfold selw33Writes at h
  unfold views31Writes round31Writes
  omega

end Keep

end BeyondImp033Selw

#print axioms BeyondImp033Selw.selw33Fill_spec
#print axioms BeyondImp033Selw.selW33_of_agree
#print axioms BeyondImp033Selw.selW33_of_frame
#print axioms BeyondImp033Selw.selW33_keep
#print axioms BeyondImp033Selw.selW33_in_views31
