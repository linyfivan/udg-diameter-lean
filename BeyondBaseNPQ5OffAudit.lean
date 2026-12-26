module

public import BeyondBaseNPQ5TypedAudit
public import BeyondBaseNPQ5CacheAudit
public import BeyondBaseNPReporterAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace UDG.Ram.BaseNPQ5Off

open UDG.Ram BaseNPLift BaseNPMergeSafe BaseNPSetupKeys BaseNPGeomClass BaseNPTarget
  BaseNPQ5Typed BaseNPQ5Cache BaseNPReporter BaseNPBfs BaselineAudit Set

section Rules

variable {w : ℕ} {A : Set ℝ}

public theorem gen_lrac_seq {d : Stmt} {dst scratch : Register} {slot : ℕ} {v : BitVec w}
    {σ : Store w} (fits : slot < 2 ^ w) (cell : σ.memory (BitVec.ofNat w slot) = some (.word v))
    (hd : ∀ σ₁ : Store w, σ₁.memory = σ.memory → σ₁.reg dst = some (.word v) →
      (∀ r : Register, r ≠ dst → r ≠ scratch → σ₁.reg r = σ.reg r) → GeneratesAt A d σ₁) :
    GeneratesAt A (.seq (loadRankArcControl dst scratch slot) d) σ :=
  GeneratesAt.seq_exec (Q := fun σ₁ ↦ σ₁.reg dst = some (.word v) ∧ σ₁.memory = σ.memory ∧
      ∀ r : Register, r ≠ dst → r ≠ scratch → σ₁.reg r = σ.reg r)
    (GeneratesAt.of_noNew (by rfl) σ)
    (fun tape c ↦ by
      obtain ⟨out, e, h1, h2, h3⟩ :=
        loadRankArcControl_exec (tape := tape) (cursor := c) dst scratch fits cell
      exact ⟨2, out, e, h1, h2, h3⟩)
    fun σ₁ ⟨h1, h2, h3⟩ ↦ hd σ₁ h2 h1 h3

public theorem gen_wordConst_seq {d : Stmt} {r : Register} {k : ℕ} {σ : Store w}
    (fits : k < 2 ^ w) (hd : GeneratesAt A d (σ.writeWord r (BitVec.ofNat w k))) :
    GeneratesAt A (.seq (.prim (.wordConst r k)) d) σ :=
  GeneratesAt.seq_exec (Q := fun σ₁ ↦ σ₁ = σ.writeWord r (BitVec.ofNat w k))
    (GeneratesAt.of_noNew (by rfl) σ)
    (fun tape c ↦ ⟨1, _, Exec.wordConst r fits, rfl⟩) fun σ₁ h ↦ h ▸ hd

end Rules

public theorem query74Target_realFree_parts :
    noNewS target74Setup = false ∧
      noNewS (.seq (loadRankArcControl 0 7 150) (.seq (.prim (.wordBinary .sub 2 2 0))
        (.seq (.prim (.wordConst 5 3)) (.seq (.prim (.wordBinary .div 2 2 5))
          (storeRankArcControl 2 7 151))))) = true ∧
      noNewS (copyWordCell 150 152) = true ∧ noNewS (copyWordCell 151 153) = true ∧
      noNewS target74Expand = true ∧ noNewS target74Append = true :=
  ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

section Setup

variable {w : ℕ} {L : Set ℝ}

public theorem target74Setup_gen {sv inB d : ℕ} {p : ℝ × ℝ} {i j : ℤ} {m : Mem w}
    {σ : Store w} (hmem : σ.memory = m)
    (fits : 256 < 2 ^ w) (inLow : 256 ≤ inB) (inFit : inB + 2 * sv + 2 < 2 ^ w)
    (sCell : Holds m 160 sv) (inCell : Holds m 225 inB)
    (xCell : m (BitVec.ofNat w (inB + 2 * sv + 1)) = some (.real p.1))
    (yCell : m (BitVec.ofNat w (inB + 2 * sv + 2)) = some (.real p.2))
    (iCell : m (BitVec.ofNat w 161) = some (.real (i : ℝ)))
    (jCell : m (BitVec.ofNat w 162) = some (.real (j : ℝ)))
    (h1 : p.1 ∈ Adm L d) (h2 : p.2 ∈ Adm L d) (hi : (i : ℝ) ∈ Adm L d)
    (hj : (j : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 2)) target74Setup σ := by
  unfold target74Setup
  gstep bumpCell_spec (mult := 2) inCell sCell
  gstep derefRealCell_spec (p := inB + 2 * sv) (x := p.1) (by cell_read) (by cell_read)
  gstep derefRealCell_spec (p := inB + 2 * sv) (x := p.2) (by cell_read) (by cell_read)
  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  exact proj74Project_gen (xS := 132) (yS := 133) (iS := 161) (jS := 162) (rS := 130)
    (by rw [hmem]; cell_read) (by rw [hmem]; cell_read) (by rw [hmem]; cell_read)
    (by rw [hmem]; cell_read) h1 h2 hi hj

end Setup

section Target

variable {n : ℕ}

theorem target74_room' {D len height M : ℕ} (npos : 1 ≤ n) (Dle : D ≤ n)
    (lenLe : len ≤ D) (hh : height ≤ Nat.clog 2 (6 * n ^ 2 + 1))
    (count : 2 * M ≤ n ^ 2 + 3 * n) :
    256 + 2 * (1 + 2 * rankArcFanout len * rankArcDepth len) ≤ seg n ∧
      3 * (height + 1) + 6 * len ≤ seg n ∧ M ≤ 3 * n ^ 2 ∧ height < seg n := by
  have quad := quadratic_le_seg n
  have frames := target74_frames_le len
  have hsq : (len + 2) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn2 : n ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hClog : height ≤ 6 * n ^ 2 + 1 :=
    hh.trans ((Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_two_pow_self).le)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

set_option maxHeartbeats 1600000 in

public theorem query74Target_gen (point : UDG.Spec.Input n) {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {s : Fin n} {o : ℕ} {g' : Fin L.G}
    {row : Fin n → List (ℕ × ℕ)} {D height cb : ℕ}
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v))
    (H : Target74Hyps m ctx L s o g' row D height cb) {σ : Store (wordWidth 96 n)}
    (hmem : σ.memory = m) :
    GeneratesAt (Adm (leaves point) 19) query74Target σ := by
  have st := H.static
  obtain ⟨bI, -, -, bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have lowSeg := low_le_seg n
  have cs : cstackBase = 256 := rfl
  have hs := s.isLt
  set xs := L.groupRecords74 g' row with hxs
  set len := target74Len xs D with hlen
  have domain : ∀ r ∈ xs, recStart74 r ≤ D ∧ recStop74 r ≤ D :=
    fun r hr ↦ ⟨(H.proper r hr).1.le.trans (H.proper r hr).2, (H.proper r hr).2⟩
  have lenLe : len ≤ D := target74Len_le domain
  have lenPos : 0 < len := denseCuts74_len_pos H.Dpos
  obtain ⟨mFle, qRoom, -, hClog⟩ := target74_room' H.npos H.Dle lenLe H.heightLe H.count
  have dirs := st.dirs.dir
  have c225 : Holds m 225 (regionBase n .input) := dirs.2.2.2.2 .input
  have c247 : Holds m 247 (regionBase n .query) := dirs.2.2.2.2 .query
  have c249 : Holds m 249 (regionBase n .cache) := dirs.2.2.2.2 .cache
  have xC : m (BitVec.ofNat _ (regionBase n .input + 2 * (s : ℕ) + 1)) =
      some (.real (ctx.point s).1) := by
    have h0 := st.input.coords (2 * (s : ℕ)) (by omega)
    rw [inputCoord_two_mul] at h0
    rw [show regionBase n .input + 2 * (s : ℕ) + 1 = regionBase n .input + 1 + 2 * (s : ℕ) by
      ring]
    exact h0
  have yC : m (BitVec.ofNat _ (regionBase n .input + 2 * (s : ℕ) + 2)) =
      some (.real (ctx.point s).2) := by
    have h0 := st.input.coords (2 * (s : ℕ) + 1) (by omega)
    rw [inputCoord_two_mul_add_one] at h0
    rw [show regionBase n .input + 2 * (s : ℕ) + 2 =
      regionBase n .input + 1 + (2 * (s : ℕ) + 1) by ring]
    exact h0

  obtain ⟨hi, hj⟩ := offset74_bounds H.offset
  obtain ⟨hS3, hR3, zero3⟩ := target74_hS point H.offset
  have hp1 : (ctx.point s).1 ∈ Adm (leaves point) 1 ∧ (ctx.point s).2 ∈ Adm (leaves point) 1 := by
    rw [hpt]; exact half_adm s
  have hi1 : ((offsetI74 o : ℤ) : ℝ) ∈ Adm (leaves point) 1 :=
    Adm.mono _ (Nat.zero_le 1) (int_mem_leaves (by omega) (by omega))
  have hj1 : ((offsetJ74 o : ℤ) : ℝ) ∈ Adm (leaves point) 1 :=
    Adm.mono _ (Nat.zero_le 1) (int_mem_leaves (by omega) (by omega))

  have hx3 : cellTransverse (offsetI74 o) (offsetJ74 o) (ctx.point s) ∈ Adm (leaves point) 3 := by
    have mem : (cellTransverse (offsetI74 o) (offsetJ74 o) (ctx.point s),
        cellForward (offsetI74 o) (offsetJ74 o) (ctx.point s)) ∈
          projClass point (offsetI74 o) (offsetJ74 o) := by
      rw [hpt]; exact ⟨s, rfl⟩
    exact (hS3 _ mem).1
  unfold query74Target
  refine gseqG hmem ((target74Setup_gen (p := ctx.point s) (i := offsetI74 o) (j := offsetJ74 o)
    (sv := s) (inB := regionBase n .input) hmem (by omega) (by omega) (by omega) H.sCell c225 xC yC H.iCell H.jCell hp1.1 hp1.2 hi1
    hj1).mono (Adm.mono _ (by norm_num)))
    (target74Setup_spec (p := ctx.point s) (i := offsetI74 o) (j := offsetJ74 o)
    (by omega) (by omega) (by omega)
    H.sCell c225 c247 c249 H.hCell H.lenCell xC yC H.iCell H.jCell) ?_
  rintro m₁ k₁ ⟨c130, c132, c133, c144, c146, c149, c150, keep₁, -⟩ σ₁ hm₁
  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  have same₁ : Same cstackBase (2 ^ wordWidth 96 n) m m₁ :=
    keep₁.same (Nat.zero_le _) (Or.inr (by omega))
  have r167 : Holds m₁ 167 len :=
    (keep₁.read (i := 167) (by omega) (Nat.zero_le _) (Or.inr (by omega))).trans H.lenCell
  have r168 : Holds m₁ 168 height :=
    (keep₁.read (i := 168) (by omega) (Nat.zero_le _) (Or.inr (by omega))).trans H.hCell

  set mF := 1 + 2 * rankArcFanout len * rankArcDepth len with hmF
  set Lay := target74Layout mF (regionBase n .query) height len with hLay
  have packed₀ := H.cache (Iio (regionBase n .query + 3 * (height + 1) + 6 * len))
    (Set.disjoint_left.mpr fun a h1 h2 ↦ by
      simp only [Set.mem_Iio, Set.mem_Ico] at h1 h2
      omega)
  have packed₁ : RankArcPackedTreeMemory Lay.writes m₁ (regionBase n .cache)
      (target74Cache ctx.point xs D o (ctx.point s)) :=
    (packed₀.congr fun a fa ha ↦ by
      simp only [Set.mem_Iio, not_lt] at ha
      exact same₁ a fa (by omega) fa).mono fun a ha ↦ by
        have := target74_writes ha
        simp only [Set.mem_Iio]
        omega

  have positive : (target74Slab o (ctx.point s)).1 < (target74Slab o (ctx.point s)).2 :=
    cellTransverseSlab_positive _ (offset74_distinct H.notSame)
  have full : ∀ t : Fin xs.length, ∀ a ∈ Icc (target74Slab o (ctx.point s)).1
      (target74Slab o (ctx.point s)).2,
      0 ≤ target74Radius o - (a - (target74Center ctx.point xs o t).1) ^ 2 :=
    fun t a ha ↦ st.valid.target74_full H.notSame H.nbr row t a ha
  have valid := buildRankArcCacheList_fieldsValid (target74Start xs D) (target74Stop xs D)
    (target74Center ctx.point xs o) (target74Radius o) _ _ positive
    (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange xs.length)
    (fun r _ a ha ↦ full r a ha)
  have cap := buildRankArcCacheList_pieceCap_canonical (target74Start xs D) (target74Stop xs D)
    (target74Center ctx.point xs o) (target74Radius o) _ _ positive
    (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange xs.length)
    Finset.univ (fun r ↦ by simp) (fun r _ a ha ↦ full r a ha)
  have probes : ∀ l h, rankRangeProbes RankArcCacheNode.interval l h
      (target74Cache ctx.point xs D o (ctx.point s)) ≤ mF := by
    intro l h
    unfold target74Cache
    rw [rankArcListCacheProbes_eq]
    have fanoutPos := (rankArcFanout_pos len).pos
    have capacity := rankArcParameters_fit len
    have layout := canonicalRankLayout_valid _ _ 0 len fanoutPos lenPos capacity
    have count := (rankRangeProbes_le _ layout
      (canonicalRankLayout_disjointFanout _ _ 0 len fanoutPos lenPos capacity)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (rankBoundaryCount_le_two l h
        (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len).block)) _)
    rw [hmF]
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using count

  unfold target74Call
  refine gen_lrac_seq (by omega) (by rw [hm₁]; exact r167) fun σ₂ m₂ r₂ o₂ ↦ ?_
  refine gen_lrac_seq (by omega) (by rw [m₂, hm₁]; exact r168) fun σ₃ m₃ r₃ o₃ ↦ ?_
  refine gen_lrac_seq (by omega) (by rw [m₃, m₂, hm₁]; exact c149) fun σ₄ m₄ r₄ o₄ ↦ ?_
  refine gen_wordConst_seq (by omega) ?_
  refine GeneratesAt.seq ?_ fun _ _ _ σ₆ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₆
  have mem5 : (σ₄.writeWord 1 (BitVec.ofNat (wordWidth 96 n) 0)).memory = m₁ := by
    rw [Store.writeWord_memory, m₄, m₃, m₂, hm₁]
  rw [binaryReportRunsProgram_eq_of_slots 149 150 (L := target74Layout 0 0 0 0) (L' := Lay)
    rfl rfl rfl rfl rfl rfl]
  refine (binaryReportRunsProgram_gen (P := mF) (lo := 0) (hi := len)
    (rootAddress := regionBase n .cache) (Lay := Lay) (R := target74Radius o)
    (left := (target74Slab o (ctx.point s)).1) (right := (target74Slab o (ctx.point s)).2)
    (x := cellTransverse (offsetI74 o) (offsetJ74 o) (ctx.point s))
    (y := cellForward (offsetI74 o) (offsetJ74 o) (ctx.point s))
    (tree := target74Cache ctx.point xs D o (ctx.point s))
    (target74_space (by omega) (by omega)) valid cap positive (cellTransverse_mem_slab _ _ _)
    probes le_rfl (by simp [hLay, target74Layout]) (by omega) (by omega)
    (by simp only [hLay, target74Layout]; omega) (by simp) ?_ ?_ ?_
    (by rw [mem5]; exact c146) (by rw [mem5]; exact c144) (by rw [mem5]; exact c130)
    (by rw [mem5]; exact c132) (by rw [mem5]; exact c133) (by rw [mem5]; exact packed₁)
    (target74Cache_good point hpt xs D o s) hS3 hx3 hR3 zero3).mono
    (Adm.mono _ (by norm_num))
  · rw [Store.writeWord_reg_other _ _ (by decide), o₄ 2 (by decide) (by decide),
      o₃ 2 (by decide) (by decide)]
    exact r₂
  · rw [Store.writeWord_reg_other _ _ (by decide), o₄ 3 (by decide) (by decide)]
    exact r₃
  · rw [Store.writeWord_reg_other _ _ (by decide)]
    exact r₄

end Target

section Loop

variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5TargetLoop_gen {w : ℕ} {A : Set ℝ} {act : Stmt} {g : Fin L.G} {m : Mem w}
    {a0 : ℕ} (fitW : 256 * seg n ≤ 2 ^ w) (P : ℕ → Mem w → ℕ → Prop)
    (inv : ∀ t m a, P t m a → Static74 m ctx L ∧ Holds m 171 g)
    (frame : ∀ t m m' a, P t m a → Q5LocFrame m m' → P t m' a)
    (inter : ∀ t m a s, t < L.groupSize g → q5Pick L g t = some s → P t m a →
      Holds m 160 s → Holds m 169 (L.groupSize g - t) →
      MemSpec act m (fun k m' ↦ P (t + 1) m' (a + k + 163) ∧
        Holds m' 169 (L.groupSize g - t)))
    (bdry : ∀ t m a, t < L.groupSize g → q5Pick L g t = none → P t m a →
      P (t + 1) m (a + 163))
    (start : P 0 m a0)
    (gen : ∀ t m a s, t < L.groupSize g → q5Pick L g t = some s → P t m a →
      Holds m 160 s → Holds m 169 (L.groupSize g - t) →
      ∀ σ : Store w, σ.memory = m → GeneratesAt A act σ)
    {σ : Store w} (hmem : σ.memory = m) :
    GeneratesAt A (q5TargetLoop act) σ := by
  have low := low_le_seg n
  obtain ⟨st0, g0⟩ := inv 0 m a0 start
  obtain ⟨-, bN, gN⟩ := st0.sizes
  have gsz := L.groupStart_add_groupSize_le g
  unfold q5TargetLoop
  refine gseq hmem (by rfl) (q5TargetInit_spec st0 fitW g0) ?_
  rintro m₁ k₁ ⟨c169, fr, -⟩ σ₁ hm₁
  have P1 : P 0 m₁ a0 := frame 0 m m₁ a0 start fun i fi hi ↦ fr i fi (by omega) (by omega)
    (by omega)
  refine whileCell_gen (Inv := fun i m ↦ i ≤ L.groupSize g ∧ (∃ a, P (L.groupSize g - i) m a) ∧
    Holds m 169 i) ?_ ?_ ?_ (N := L.groupSize g) ?_
  · rintro i m' ⟨hi, -, hc⟩
    exact ⟨hc, by omega⟩
  ·
    rintro i m' ⟨hi, ⟨a, hP⟩, hc⟩
    obtain ⟨st, gc⟩ := inv _ _ _ hP
    unfold q5TargetBody
    refine MemSpec.bind (q5Locate_spec st fitW gc hc (by omega) hi) ?_
    rintro k₁ m₂ ⟨hpos, c160, c159, keep, same, -⟩
    have fr1 : Q5LocFrame m' m₂ := by
      intro j fj hj
      rcases hj with hj | hj
      · exact same.read fj (Nat.zero_le _) hj
      · exact keep.read fj hj.1 (Or.inr (Nat.zero_le _))
    have P2 := frame _ _ _ _ hP fr1
    have k169 : m₂ (BitVec.ofNat w 169) = m' (BitVec.ofNat w 169) :=
      keep.read (by omega) (by omega) (Or.inr (by omega))
    have c169₂ : Holds m₂ 169 (L.groupSize g - (L.groupSize g - (i + 1))) := by
      rw [show L.groupSize g - (L.groupSize g - (i + 1)) = i + 1 by omega, Holds, k169]
      exact hc
    refine MemSpec.bind (Q₁ := fun k m₃ ↦
      (∃ a', P (L.groupSize g - (i + 1) + 1) m₃ a') ∧ Holds m₃ 169 (i + 1)) ?_ ?_
    · by_cases hb : L.member ⟨_, hpos⟩ ∈ L.bd
      · have pick := q5Pick_none L hpos hb
        have nz : BitVec.ofNat w (L.bdIndexSucc (L.member ⟨_, hpos⟩)) ≠ 0 :=
          ofNat_word_ne_zero (L.bdIndexSucc_pos_iff.mpr hb) (by
            have := q5_bdIndexSucc_le L (L.member ⟨_, hpos⟩); omega)
        refine MemSpec.iteCell_nonzero c159 nz (MemSpec.mono (q5Skip_spec (by omega)) ?_)
        rintro k m₃ ⟨rfl, rfl⟩
        exact ⟨⟨_, bdry _ _ _ (by omega) pick P2⟩, by rw [Holds, k169]; exact hc⟩
      · have pick := q5Pick_some L hpos rfl hb
        have z : BitVec.ofNat w (L.bdIndexSucc (L.member ⟨_, hpos⟩)) = 0 := by
          rw [L.bdIndexSucc_of_not_mem hb]; rfl
        have c159z : m₂ (BitVec.ofNat w 159) = some (.word 0) := by rw [← z]; exact c159
        refine MemSpec.iteCell_zero c159z (MemSpec.mono (inter _ _ _ _ (by omega) pick P2 c160
          c169₂) ?_)
        rintro k m₃ ⟨hP3, hc3⟩
        refine ⟨⟨_, hP3⟩, ?_⟩
        rw [show L.groupSize g - (L.groupSize g - (i + 1)) = i + 1 by omega] at hc3
        exact hc3
    · rintro k₂ m₃ ⟨⟨a', hP3⟩, hc3⟩
      refine MemSpec.mono (subConstCell_spec (a := i + 1) (k := 1) hc3 (by omega) (by omega)
        (by omega)) ?_
      rintro k₃ m₄ ⟨-, rfl⟩
      refine ⟨by omega, ⟨a', ?_⟩, by q5_read [Nat.add_sub_cancel]⟩
      have e : L.groupSize g - i = L.groupSize g - (i + 1) + 1 := by omega
      rw [e]
      exact frame _ _ _ _ hP3 fun j fj hj ↦ by cell_read
  ·
    rintro i τ ⟨hi, ⟨a, hP⟩, hc⟩
    obtain ⟨st, gc⟩ := inv _ _ _ hP
    unfold q5TargetBody
    refine gseq rfl (by rfl) (q5Locate_spec st fitW gc hc (by omega) hi) ?_
    rintro m₂ k₂ ⟨hpos, c160, c159, keep, same, -⟩ σ₂ hσ₂
    have fr1 : Q5LocFrame τ.memory m₂ := by
      intro j fj hj
      rcases hj with hj | hj
      · exact same.read fj (Nat.zero_le _) hj
      · exact keep.read fj hj.1 (Or.inr (Nat.zero_le _))
    have P2 := frame _ _ _ _ hP fr1
    have k169 : m₂ (BitVec.ofNat w 169) = τ.memory (BitVec.ofNat w 169) :=
      keep.read (by omega) (by omega) (Or.inr (by omega))
    have c169₂ : Holds m₂ 169 (L.groupSize g - (L.groupSize g - (i + 1))) := by
      rw [show L.groupSize g - (L.groupSize g - (i + 1)) = i + 1 by omega, Holds, k169]
      exact hc
    refine GeneratesAt.seq ?_ fun _ _ _ σ₃ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₃
    by_cases hb : L.member ⟨_, hpos⟩ ∈ L.bd
    · have nz : BitVec.ofNat w (L.bdIndexSucc (L.member ⟨_, hpos⟩)) ≠ 0 :=
        ofNat_word_ne_zero (L.bdIndexSucc_pos_iff.mpr hb) (by
          have := q5_bdIndexSucc_le L (L.member ⟨_, hpos⟩); omega)
      exact GeneratesAt.ite_cell (by omega) (by rw [hσ₂]; exact c159) (fun h ↦ absurd h nz)
        fun _ σ' _ ↦ GeneratesAt.of_noNew (by rfl) σ'
    · have pick := q5Pick_some L hpos rfl hb
      have z : BitVec.ofNat w (L.bdIndexSucc (L.member ⟨_, hpos⟩)) = 0 := by
        rw [L.bdIndexSucc_of_not_mem hb]; rfl
      have c159z : m₂ (BitVec.ofNat w 159) = some (.word 0) := by rw [← z]; exact c159
      exact GeneratesAt.ite_cell (by omega) (by rw [hσ₂]; exact c159z)
        (fun _ σ' h' ↦ gen _ _ _ _ (by omega) pick P2 c160 c169₂ σ' (h'.trans hσ₂))
        fun h ↦ (h rfl).elim
  · rw [hm₁]
    exact ⟨le_rfl, ⟨a0, by simpa using P1⟩, c169⟩

public theorem q5OffMember_hyps {C ε : ℝ} {m0 : Mem (wordWidth 96 n)}
    (st : Static74 m0 ctx L) (npos : 1 ≤ n) {g g' : Fin L.G} {o : ℕ} (ho : o < 25)
    (h12 : o ≠ 12) (nbr : L.groupNeighbour ctx.point g o = (g' : ℕ) + 1)
    {row : Fin n → List (ℕ × ℕ)} {D cb bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    {q0 : ℝ × ℝ} (hq0 : ∀ v, L.grpOf v = g → halfUnitCell (ctx.point v) = halfUnitCell q0)
    (Dpos : 0 < D) (Dle : D ≤ n)
    (proper : ∀ r ∈ L.groupRecords74 g' row, recStart74 r < recStop74 r ∧ recStop74 r ≤ D)
    (count : 2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n)
    (cache : ∀ mutable : Set ℕ,
      Disjoint mutable (Ico (regionBase n .cache) (regionBase n .cache + cacheCells n)) →
      RankArcPackedTreeMemory mutable m0 (regionBase n .cache)
        (target74Cache ctx.point (L.groupRecords74 g' row) D o q0))
    (cutLow : regionBase n .build ≤ cb)
    (cutFit : cb + (target74Cuts (L.groupRecords74 g' row) D).card < 2 ^ wordWidth 96 n)
    (cutTable : ∀ i < (target74Cuts (L.groupRecords74 g' row) D).card,
      Holds m0 (cb + i) (rankCutValue (target74Cuts (L.groupRecords74 g' row) D) i))
    (iCell : m0 (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ)))
    (jCell : m0 (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ)))
    (cbCell : Holds m0 166 cb) (lenCell : Holds m0 167 (target74Len (L.groupRecords74 g' row) D))
    (hCell : Holds m0 168 (Nat.clog 2 (6 * n ^ 2 + 1))) (listLow : regionBase n .bfsWork ≤ bT)
    {t : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ} {s : Fin n} (ht : t < L.groupSize g)
    (pick : q5Pick L g t = some s)
    (inv : Q5OffInvC C ε m0 ctx L g o D bT kT prev order ground rows0 t m a)
    (c160 : Holds m 160 s) :
    Target74Hyps m ctx L s o g' row D (Nat.clog 2 (6 * n ^ 2 + 1)) cb := by
  obtain ⟨bI, bT', bS, bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have domain : ∀ r ∈ L.groupRecords74 g' row, recStart74 r ≤ D ∧ recStop74 r ≤ D :=
    fun r hr ↦ ⟨(proper r hr).1.le.trans (proper r hr).2, (proper r hr).2⟩
  have lenLe := denseCuts74_len_le domain
  have heightFit : target74Len (L.groupRecords74 g' row) D ≤ 2 ^ Nat.clog 2 (6 * n ^ 2 + 1) := by
    have p := Nat.le_pow_clog (b := 2) (by norm_num) (6 * n ^ 2 + 1)
    have : target74Len (L.groupRecords74 g' row) D ≤ 6 * n ^ 2 + 1 := by
      unfold target74Len target74Cuts; nlinarith
    omega
  obtain ⟨blk, fa, lst, c165, s1, s2, s3, sIn, sQ, sB, clk⟩ := inv
  obtain ⟨hlt, hs, hbd⟩ := q5Pick_mem L pick
  have grp : L.grpOf s = g := by
    rw [hs]
    exact (st.valid.member_grpOf_eq_iff g _).mpr ⟨by simp, by simp; omega⟩
  have stm := q5_static_of_same st s3 sIn (by omega)
  have rd (i v : ℕ) (h : Holds m0 i v) (li : 161 ≤ i) (ui : i < 169) (ni : i ≠ 165) :
      Holds m i v := by
    rcases Nat.lt_or_ge i 165 with c | c
    · exact h.of_same s1 (by omega) li c
    · exact h.of_same s2 (by omega) (by omega) ui
  exact
    { static := stm, npos := npos, interior := hbd, offset := ho, notSame := h12,
      nbr := by rw [grp]; exact nbr, Dpos := Dpos, Dle := Dle, proper := proper,
      count := count, heightFit := heightFit, heightLe := le_rfl,
      cache := by
        rw [target74Cache_cell ctx.point (L.groupRecords74 g' row) D o (hq0 s grp)]
        exact q5_cache_of_same cache sB (fun a ha ↦ by
          simp only [mem_Ico] at ha; simp only [mem_Ici]; omega)
      cutLow := cutLow, cutFit := cutFit,
      cutTable := fun i hi ↦ (cutTable i hi).of_same sB (by omega) (by omega) (by omega)
      sCell := c160,
      iCell := by rw [s1.read (by omega) (by omega) (by omega)]; exact iCell
      jCell := by rw [s1.read (by omega) (by omega) (by omega)]; exact jCell
      cbCell := rd _ _ cbCell (by omega) (by omega) (by omega)
      lenCell := rd _ _ lenCell (by omega) (by omega) (by omega)
      hCell := rd _ _ hCell (by omega) (by omega) (by omega) }

public theorem q5OffTargets_gen (point : UDG.Spec.Input n)
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v)) {C ε : ℝ} (rep : Q3ContractC C ε)
    {m0 : Mem (wordWidth 96 n)}
    (st : Static74 m0 ctx L) (npos : 1 ≤ n) {g g' : Fin L.G} {o : ℕ} (ho : o < 25)
    (h12 : o ≠ 12) (nbr : L.groupNeighbour ctx.point g o = (g' : ℕ) + 1)
    {row : Fin n → List (ℕ × ℕ)} {D cb bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    {q0 : ℝ × ℝ} (hq0 : ∀ v, L.grpOf v = g → halfUnitCell (ctx.point v) = halfUnitCell q0)
    (Dpos : 0 < D) (Dle : D ≤ n)
    (proper : ∀ r ∈ L.groupRecords74 g' row, recStart74 r < recStop74 r ∧ recStop74 r ≤ D)
    (count : 2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n)
    (stored : ∀ v, L.grpOf v = g' → LocalRuns order ground (prev v) (row v))
    (big : ground.card ≤ D)
    (cache : ∀ mutable : Set ℕ,
      Disjoint mutable (Ico (regionBase n .cache) (regionBase n .cache + cacheCells n)) →
      RankArcPackedTreeMemory mutable m0 (regionBase n .cache)
        (target74Cache ctx.point (L.groupRecords74 g' row) D o q0))
    (cutLow : regionBase n .build ≤ cb)
    (cutFit : cb + (target74Cuts (L.groupRecords74 g' row) D).card < 2 ^ wordWidth 96 n)
    (cutTable : ∀ i < (target74Cuts (L.groupRecords74 g' row) D).card,
      Holds m0 (cb + i) (rankCutValue (target74Cuts (L.groupRecords74 g' row) D) i))
    (list : RowListBuild74 m0 bT kT rows0) (listLow : regionBase n .bfsWork ≤ bT)
    (room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length +
      (q5Interior L g (L.groupSize g)).length * D) ≤ regionBase n .query)
    (gCell : Holds m0 171 g)
    (iCell : m0 (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ)))
    (jCell : m0 (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ)))
    (bCell : Holds m0 163 bT) (kCell : Holds m0 164 kT) (rCell : Holds m0 165 rows0.length)
    (cbCell : Holds m0 166 cb) (lenCell : Holds m0 167 (target74Len (L.groupRecords74 g' row) D))
    (hCell : Holds m0 168 (Nat.clog 2 (6 * n ^ 2 + 1))) {σ : Store (wordWidth 96 n)}
    (hmem : σ.memory = m0) :
    GeneratesAt (Adm (leaves point) 19) (q5TargetLoop query74Target) σ := by
  obtain ⟨bI, bT', bS, bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have domain : ∀ r ∈ L.groupRecords74 g' row, recStart74 r ≤ D ∧ recStop74 r ≤ D :=
    fun r hr ↦ ⟨(proper r hr).1.le.trans (proper r hr).2, (proper r hr).2⟩
  have lenLe := denseCuts74_len_le domain
  have gsz := L.groupStart_add_groupSize_le g
  have hyps := @q5OffMember_hyps n ctx L C ε m0 st npos g g' o ho h12 nbr row D cb bT kT prev
    order ground rows0 q0 hq0 Dpos Dle proper count cache cutLow cutFit cutTable iCell jCell
    cbCell lenCell hCell listLow
  refine q5TargetLoop_gen (ctx := ctx) (L := L) (g := g) (a0 := 0) fitW
    (Q5OffInvC C ε m0 ctx L g o D bT kT prev order ground rows0) ?_ ?_ ?_ ?_ ?_ ?_ hmem
  ·
    rintro t m a ⟨blk, -, -, -, -, -, s3, sIn, -, -, -⟩
    refine ⟨q5_static_of_same st s3 sIn (by omega), ?_⟩
    exact gCell.of_same s3 (by omega) (by omega) (by unfold cstackBase; omega)
  ·
    rintro t m m' a ⟨blk, fa, lst, c165, s1, s2, s3, sIn, sQ, sB, clk⟩ fr
    have sm : ∀ lo hi, (161 ≤ lo ∧ hi ≤ 169) ∨ 170 ≤ lo → Same lo hi m m' :=
      fun lo hi h i fi li ui ↦ fr i fi (by omega)
    refine ⟨blk, fa, lst.of_same (sm _ _ (Or.inr (by omega))), ?_,
      s1.trans (sm 161 165 (by omega)), s2.trans (sm 166 169 (by omega)),
      s3.trans (sm 170 cstackBase (by omega)), sIn.trans (sm _ _ (Or.inr (by omega))),
      sQ.trans (sm _ _ (Or.inr (by omega))), sB.trans (sm _ _ (Or.inr (by omega))), clk⟩
    rw [Holds, fr 165 (by omega) (by omega)]
    exact c165
  ·
    rintro t m a s ht pick hI c160 c169
    have H := hyps ht pick hI c160
    obtain ⟨blk, fa, lst, c165, s1, s2, s3, sIn, sQ, sB, clk⟩ := hI
    have blkLen := fa.length_eq
    have intLt : (q5Interior L g t).length + 1 ≤ (q5Interior L g (L.groupSize g)).length := by
      have := q5Interior_length_mono L g (show t + 1 ≤ L.groupSize g by omega)
      rw [q5Interior_succ_some L g pick, List.length_append] at this
      simpa using this
    have sumLe := q5_forall₂_sum_le (fa.imp fun _ _ h ↦ ⟨h.1, h.2.1⟩)
    have rd (i v : ℕ) (h : Holds m0 i v) (li : 161 ≤ i) (ui : i < 169) (ni : i ≠ 165) :
        Holds m i v := by
      rcases Nat.lt_or_ge i 165 with c | c
      · exact h.of_same s1 (by omega) li c
      · exact h.of_same s2 (by omega) (by omega) ui
    have rbEq := runsBefore_append_full rows0 blk
    have mulLe : (blk.length + 1) * D ≤ (q5Interior L g (L.groupSize g)).length * D :=
      Nat.mul_le_mul_right _ (by omega)
    refine MemSpec.mono (rep H stored big lst (by simp only [List.length_append]; omega) listLow
      (by rw [rbEq]; rw [Nat.succ_mul] at mulLe; omega)
      (rd _ _ bCell (by omega) (by omega) (by omega))
      (rd _ _ kCell (by omega) (by omega) (by omega))
      (by rw [List.length_append]; exact c165)) ?_
    rintro c m' ⟨runs, rl, lst', typ, c165', -, s160, s166, sIn', sQ', sB', -, -, cost, can,
      stops⟩
    refine ⟨⟨blk ++ [runs], ?_, by rw [← List.append_assoc]; exact lst', ?_,
      s1.trans (s160.mono (by omega) le_rfl),
      s2.trans (s166.mono le_rfl (by unfold cstackBase; omega)),
      s3.trans (s166.mono (by omega) le_rfl),
      sIn.trans (sIn'.mono le_rfl (by simp only [List.length_append]; omega)), ?_,
      sB.trans sB', ?_⟩, ?_⟩
    · rw [q5Interior_succ_some L g pick]
      exact List.rel_append fa (List.Forall₂.cons ⟨typ, rl, can, stops⟩ List.Forall₂.nil)
    · simp only [List.length_append, List.length_cons, List.length_nil] at c165' ⊢
      rw [show rows0.length + (blk.length + (0 + 1)) = rows0.length + blk.length + 1 by omega]
      exact c165'
    · rw [rbEq] at sQ'
      refine (sQ.mono (by simp only [List.map_append, List.sum_append]; omega) le_rfl).trans ?_
      refine sQ'.mono (by simp only [List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]; omega) le_rfl
    · rw [q5RunCost_snoc]
      push_cast
      linarith
    · rw [Holds, s166.read (by omega) (by omega) (by unfold cstackBase; omega)]
      exact c169
  ·
    rintro t m a ht pick ⟨blk, fa, lst, c165, s1, s2, s3, sIn, sQ, sB, clk⟩
    refine ⟨blk, by rw [q5Interior_succ_none L g pick]; exact fa, lst, c165, s1, s2, s3, sIn, sQ,
      sB, ?_⟩
    push_cast
    linarith
  ·
    exact ⟨[], by rw [q5Interior_zero]; exact List.Forall₂.nil, by simpa using list,
      by simpa using rCell, Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _,
      by simpa using Same.refl _ _ _, Same.refl _ _ _, by simp [q5RunCost_nil]⟩
  ·
    rintro t m a s ht pick hI c160 c169 τ hτ
    exact query74Target_gen point hpt (hyps ht pick hI c160) hτ

end Loop

section Tail

variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

set_option maxHeartbeats 1600000 in

public theorem q5OffTail2_gen (point : UDG.Spec.Input n)
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v)) {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) {g g' : Fin L.G} {o : ℕ} (ho : o < 25) (h12 : o ≠ 12)
    (nbr : L.groupNeighbour ctx.point g o = (g' : ℕ) + 1) {row : Fin n → List (ℕ × ℕ)} {D : ℕ}
    (Dpos : 0 < D)
    (proper : ∀ r ∈ L.groupRecords74 g' row, recStart74 r < recStop74 r ∧ recStop74 r ≤ D)
    (count : 2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n)
    (records : CacheRecordWords m
      (rankCutIndex (target74Cuts (L.groupRecords74 g' row) D) ∘ recStart74)
      (rankCutIndex (target74Cuts (L.groupRecords74 g' row) D) ∘ recStop74)
      (recCenter74 ctx.point) (q5RecBase n) (L.groupRecords74 g' row))
    (c153 : Holds m 153 (L.groupRecords74 g' row).length)
    (c154 : Holds m 154 (target74Len (L.groupRecords74 g' row) D)) (c171 : Holds m 171 g)
    (iCell : m (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ)))
    (jCell : m (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ)))
    {σ : Store (wordWidth 96 n)} (hmem : σ.memory = m) :
    GeneratesAt (Adm (leaves point) 19) q5OffTail2 σ := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have h27 : segBase n 27 = 27 * seg n := rfl
  obtain ⟨room1, room2, room3, room4, room5, room6⟩ :=
    q5RecBase_room n (L.groupRecords74 g' row).length count
  have gzpos := q5_groupSize_pos st.valid g
  unfold q5OffTail2
  refine gseq hmem (by rfl) (q5TargetInit_spec st fitW c171) ?_
  rintro m₁ k₁ ⟨c169, fr1, -⟩ σ₁ hm₁
  have same₁ : ∀ i, i < 2 ^ wordWidth 96 n → (i < 157 ∨ (159 ≤ i ∧ i ≠ 169)) →
      m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) :=
    fun i fi hi ↦ fr1 i fi (by omega) (by omega) (by omega)
  have st₁ : Static74 m₁ ctx L := st.of_same (by omega)
    (fun i fi li ui ↦ same₁ i fi (by unfold low74Dir at li; omega))
    (fun i fi li ui ↦ same₁ i fi (by omega)) (fun i fi li ui ↦ same₁ i fi (by omega))
  have c171₁ : Holds m₁ 171 g := by rw [Holds, same₁ 171 (by omega) (by omega)]; exact c171
  refine gseq hm₁ (by rfl) (q5Locate_spec st₁ fitW c171₁ c169 gzpos le_rfl) ?_
  rintro m₂ k₂ ⟨hpos, c160, -, keep2, same2, -⟩ σ₂ hm₂
  set s0 := L.member ⟨L.groupStart g + (L.groupSize g - L.groupSize g), hpos⟩ with hs0
  have grp0 : L.grpOf s0 = g := (st.valid.member_grpOf_eq_iff g _).mpr ⟨by simp, by simp; omega⟩
  have same₂ : ∀ i, i < 2 ^ wordWidth 96 n → (i < 155 ∨ (161 ≤ i ∧ i ≠ 169)) →
      m₂ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    intro i fi hi
    rcases hi with hi | hi
    · rw [same2.read fi (Nat.zero_le _) hi]; exact same₁ i fi (by omega)
    · rw [keep2.read fi hi.1 (Or.inr (Nat.zero_le _))]; exact same₁ i fi (by omega)
  have dir₂ : Dir74 m₂ n ctx.Δ := Dir74.of_same st.dirs.dir
    (fun i fi li ui ↦ same₂ i fi (by unfold low74Dir at li; omega)) (by unfold cstackBase; omega)
  refine gseq hm₂ (by rfl) (q5RecBaseProg_spec dir₂ fitW (dst := 152) (scr := 156) (by omega)
    (by omega) (by omega)) ?_
  rintro m₃ k₃ ⟨c152, fr3, -⟩ σ₃ hm₃
  have same₃ : ∀ i, i < 2 ^ wordWidth 96 n → ((i < 155 ∧ i ≠ 152) ∨ (161 ≤ i ∧ i ≠ 169)) →
      m₃ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) :=
    fun i fi hi ↦ (fr3 i fi (by omega) (by omega)).trans (same₂ i fi (by omega))
  have c160₃ : Holds m₃ 160 s0 := by
    rw [Holds, fr3 160 (by omega) (by omega) (by omega)]; exact c160
  refine gseq hm₃ (by rfl) (copyWordCell_spec (v := BitVec.ofNat _ (q5RecBase n)) c152) ?_
  rintro m₄ k₄ ⟨-, rfl⟩ σ₄ hm₄
  have st₄ : Static74 (cellUpdate m₃ 155 (.word (BitVec.ofNat _ (q5RecBase n)))) ctx L :=
    st.of_same (by omega)
      (fun i fi li ui ↦ by unfold low74Dir at li; cell_read [same₃ i fi (by omega)])
      (fun i fi li ui ↦ by cell_read [same₃ i fi (by omega)])
      (fun i fi li ui ↦ by cell_read [same₃ i fi (by omega)])
  have recs₄ := CacheRecordWords.of_same
    (m' := cellUpdate m₃ 155 (.word (BitVec.ofNat _ (q5RecBase n))))
    (fun i fi li ui ↦ by unfold q5RecBase at li; cell_read [same₃ i fi (by omega)])
    (by omega) records
  rw [← hm₄] at st₄ recs₄
  exact (query74ProjectBuild_safe point (σ := σ₄) (s := s0) hpt ho st₄ h12
    (by rw [grp0]; exact nbr) Dpos proper count (by unfold q5RecBase cstackBase; omega)
    (by unfold q5RecBase cstackBase; omega) (Or.inl le_rfl) (by omega) room2 recs₄
    (by rw [hm₄]; q5_read)
    (by rw [hm₄, Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega),
      same₃ 153 (by omega) (by omega)]; exact c153)
    (by rw [hm₄, Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega),
      same₃ 154 (by omega) (by omega)]; exact c154)
    (by rw [hm₄]; q5_read)
    (by rw [hm₄]; q5_read)
    (by rw [hm₄, cellUpdate_other _ _ (by omega) (by omega) (by omega),
      same₃ 161 (by omega) (by omega)]; exact iCell)
    (by rw [hm₄, cellUpdate_other _ _ (by omega) (by omega) (by omega),
      same₃ 162 (by omega) (by omega)]; exact jCell)).2.1

end Tail

section Off

variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

set_option maxHeartbeats 1600000 in

public theorem q5OffCase_gen (point : UDG.Spec.Input n)
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v)) {C ε : ℝ} (rep : Q3ContractC C ε)
    {σ : Store (wordWidth 96 n)} {g g' : Fin L.G} {p : Fin L.count} {o : ℕ}
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    (h : Q5OffEntry ctx σ.memory L g g' p o row D bS bT kT prev order ground rows0) :
    GeneratesAt (Adm (leaves point) 19) q5OffCase σ := by
  obtain ⟨st, npos, hp, ho, h12, nbr, Dpos, Dle, rowsOk, count, stored, big, src, srcLow,
    srcBelow, list, room, roomQ, c150, c171, c173, c174, c175, iCell, jCell, c163, c164, c165,
    c168⟩ := h
  obtain ⟨m, hmem⟩ : ∃ m, σ.memory = m := ⟨_, rfl⟩
  rw [hmem] at st src list c150 c171 c173 c174 c175 iCell jCell c163 c164 c165 c168
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have h27 : segBase n 27 = 27 * seg n := rfl
  have hV : regionBase n .views = 8 * seg n := rfl
  have hSo : regionBase n .sort = 7 * seg n := rfl
  set N := (L.groupRecords74 g' row).length with hN
  obtain ⟨room1, room2, room3, room4, room5, room6⟩ := q5RecBase_room n N count
  have listLow : regionBase n .bfsWork ≤ bT := by omega
  have listEnd := list.2.1
  have listTop : bT + kT + 1 + 3 * runsBefore rows0 rows0.length ≤ regionBase n .query := by
    have := Nat.zero_le ((q5Interior L g (L.groupSize g)).length * D); omega
  obtain ⟨u, hu⟩ := st.valid.grp_surj g
  have hp' : ∀ v, L.grpOf v = g' → L.pieceOf v = p := fun v hv ↦ by
    have nbr' : L.groupNeighbour ctx.point (L.grpOf u) o = (g' : ℕ) + 1 := by rw [hu]; exact nbr
    rw [((st.valid.mem_groupNeighbour_iff nbr' v).mp hv).1]
    exact hp u hu
  have proper : ∀ r ∈ L.groupRecords74 g' row, recStart74 r < recStop74 r ∧ recStop74 r ≤ D :=
    fun r hr ↦ by
      obtain ⟨hg, hm⟩ := (st.valid.mem_groupRecords74 g' row r).mp hr
      exact rowsOk r.2 (hp' r.2 hg) r.1 hm
  have domain : ∀ r ∈ L.groupRecords74 g' row, recStart74 r ≤ D ∧ recStop74 r ≤ D :=
    fun r hr ↦ ⟨(proper r hr).1.le.trans (proper r hr).2, (proper r hr).2⟩
  have cardLe : (target74Cuts (L.groupRecords74 g' row) D).card ≤ 2 * N + 2 := denseCuts74_card
  unfold q5OffCase
  refine gseq hmem (by rfl) (subConstCell_spec (a := (g' : ℕ) + 1) (k := 1) c150 (by omega)
    (by omega) (by omega) (by omega)) ?_
  rintro m₀ k₀ ⟨-, rfl⟩ σ₀ hm₀

  have s0r (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (hi : i ≠ 140) :
      cellUpdate m 140 (.word (BitVec.ofNat _ ((g' : ℕ) + 1 - 1))) (BitVec.ofNat _ i) =
        m (BitVec.ofNat _ i) := cellUpdate_other _ _ fi (by omega) hi
  have st₀ : Static74 (cellUpdate m 140 (.word (BitVec.ofNat _ ((g' : ℕ) + 1 - 1)))) ctx L :=
    st.of_same (by omega) (fun i fi li ui ↦ s0r i fi (by unfold low74Dir at li; omega))
      (fun i fi li ui ↦ s0r i fi (by omega)) (fun i fi li ui ↦ s0r i fi (by omega))
  have src₀ := RowList74.of_same src (m' := cellUpdate m 140
    (.word (BitVec.ofNat _ ((g' : ℕ) + 1 - 1)))) (fun i fi li ui ↦ s0r i fi (by omega))
  have c140 : Holds (cellUpdate m 140 (.word (BitVec.ofNat _ ((g' : ℕ) + 1 - 1)))) 140 g' := by
    rw [Nat.add_sub_cancel]; exact cellUpdate_same _ _ _
  refine gseq hm₀ (by rfl) (q5Gather_spec st₀ fitW hp' src₀ srcLow (by omega) count c140
    (by rw [Holds, s0r 173 (by omega) (by omega)]; exact c173)
    (by rw [Holds, s0r 174 (by omega) (by omega)]; exact c174)) ?_
  rintro m₁ k₁ ⟨recs₁, c143₁, keep₁, st₁, -, cost₁⟩ σ₁ hm₁
  have t1 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 159 ≤ i) (ui : i < q5RecBase n)
      (hi : i ≠ 140) : m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) :=
    (keep₁.read fi li (Or.inl ui)).trans (s0r i fi hi)
  have h1 (i v : ℕ) (h : Holds m i v) (li : 159 ≤ i) (ui : i < 256) : Holds m₁ i v := by
    rw [Holds, t1 i (by omega) li (by unfold q5RecBase; omega) (by omega)]; exact h
  refine gseq hm₁ (by rfl) (q5OffTail1_spec st₁ fitW (query74Dense_room Dle count).2 Dle domain
    count recs₁ c143₁ (h1 _ _ c175 (by omega) (by omega))) ?_
  rintro m₂ k₂ ⟨recs₂, cuts₂, c153₂, c154₂, c166₂, c167₂, sa₂, keep₂, sb₂, st₂, cost₂⟩ σ₂ hm₂
  have t2 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 168 ≤ i) (ui : i < regionBase n .sort) :
      m₂ (BitVec.ofNat _ i) = m₁ (BitVec.ofNat _ i) := keep₂.read fi li (Or.inl ui)
  have h2 (i v : ℕ) (h : Holds m i v) (li : 160 ≤ i) (ui : i < 256) (hi : i ≤ 165 ∨ 168 ≤ i) :
      Holds m₂ i v := by
    have := h1 i v h (by omega) ui
    rcases hi with hi | hi
    · rw [Holds, sa₂.read (by omega) (by omega) (by omega)]; exact this
    · rw [Holds, t2 i (by omega) hi (by omega)]; exact this
  have r2 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 160 ≤ i) (ui : i < 166) :
      m₂ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [sa₂.read fi li ui, t1 i fi (by omega) (by unfold q5RecBase; omega) (by omega)]
  have i₂ : m₂ (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ)) := by
    rw [r2 161 (by omega) (by omega) (by omega)]; exact iCell
  have j₂ : m₂ (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ)) := by
    rw [r2 162 (by omega) (by omega) (by omega)]; exact jCell
  have d171 := h2 _ _ c171 (by omega) (by omega) (by omega)
  refine gseqG hm₂ (q5OffTail2_gen point hpt st₂ ho h12 nbr Dpos proper count recs₂ c153₂ c154₂
    d171 i₂ j₂ hm₂) (q5OffTail2_spec st₂ h12 nbr Dpos proper count recs₂ c153₂ c154₂ d171 i₂ j₂)
    ?_
  rintro m₃ k₃ ⟨s0, grp0, cache₃, keep₃, same₃, st₃, cost₃⟩ σ₃ hm₃
  have h3 (i v : ℕ) (h : Holds m₂ i v) (li : 161 ≤ i) (ui : i < 256) (hi : i ≠ 169) :
      Holds m₃ i v := by
    rcases Nat.lt_or_ge i 169 with c | c
    · rw [Holds, same₃.read (by omega) li c]; exact h
    · rw [Holds, keep₃.read (by omega) (by omega) (Or.inl (by unfold q5RecBase; omega))]
      exact h
  have hq0 : ∀ v, L.grpOf v = g → halfUnitCell (ctx.point v) = halfUnitCell (ctx.point s0) :=
    fun v hv ↦ ((st.valid.grp_spec v s0).mp (hv.trans grp0.symm)).2

  have listSame : Same bT (bT + kT + 1 + 3 * runsBefore rows0 rows0.length) m m₃ := by
    intro i fi li ui
    rw [keep₃.read fi (by omega) (Or.inl (by unfold q5RecBase; omega)),
      sb₂.read fi (by omega) (by omega),
      t1 i fi (by omega) (by unfold q5RecBase; omega) (by omega)]
  have cut₃ : ∀ i < (target74Cuts (L.groupRecords74 g' row) D).card,
      Holds m₃ (regionBase n .build + i)
        (rankCutValue (target74Cuts (L.groupRecords74 g' row) D) i) := fun i hi ↦ by
    rw [Holds, keep₃.read (by omega) (by omega) (Or.inl (by unfold q5RecBase; omega))]
    exact cuts₂ i hi
  exact q5OffTargets_gen point hpt rep st₃ npos ho h12 nbr hq0 Dpos Dle proper count stored
    big cache₃ le_rfl (by omega) cut₃ (list.of_same (listSame.mono le_rfl le_rfl)) listLow room
    roomQ (h3 _ _ d171 (by omega) (by omega) (by omega))
    (by rw [same₃.read (by omega) (by omega) (by omega)]; exact i₂)
    (by rw [same₃.read (by omega) (by omega) (by omega)]; exact j₂)
    (h3 _ _ (h2 _ _ c163 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega))
    (h3 _ _ (h2 _ _ c164 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega))
    (h3 _ _ (h2 _ _ c165 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega))
    (h3 _ _ c166₂ (by omega) (by omega) (by omega)) (h3 _ _ c167₂ (by omega) (by omega) (by omega))
    (h3 _ _ (h2 _ _ c168 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)) hm₃

end Off

section Catalogue

variable {n : ℕ}

public theorem main38Ctx_point (point : UDG.Spec.Input n) (L : StaticData74 n) :
    (BeyondImp038Param.main38Ctx point L).point = fun v ↦ halfCoordinates (point v) := rfl

public theorem hOff_holds (point : UDG.Spec.Input n) : HOff point := by
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC 1 one_pos
  intro L σ g g' p o row D bS bT kT prev order ground rows0 h
  exact q5OffCase_gen point (main38Ctx_point point L) rep h

public theorem q5TypedPiece74_generatesAt {point : UDG.Spec.Input n}
    {σ : Store (wordWidth 96 n)} (h : BaselineEntry38 point q5TypedPiece74 σ) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) q5TypedPiece74 σ :=
  q5TypedPiece74_generatesAt_of (hOff_holds point) h

end Catalogue

end UDG.Ram.BaseNPQ5Off

section Audit
open UDG.Ram.BaseNPQ5Off
#print axioms gen_lrac_seq
#print axioms gen_wordConst_seq
#print axioms query74Target_realFree_parts
#print axioms target74Setup_gen
#print axioms target74_room'
#print axioms query74Target_gen
#print axioms q5TargetLoop_gen
#print axioms q5OffMember_hyps
#print axioms q5OffTargets_gen
#print axioms q5OffTail2_gen
#print axioms q5OffCase_gen
#print axioms main38Ctx_point
#print axioms hOff_holds
#print axioms q5TypedPiece74_generatesAt
end Audit
