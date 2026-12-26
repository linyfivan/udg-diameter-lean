module

public import Query74RecordsProjectAudit
public import Query74SameCellAudit

namespace BaselineAudit
open UDG.Ram Set

public theorem MemSpec.whileCell_acc {w : ℕ} {slot : ℕ} {body : Stmt}
    (Inv : ℕ → Mem w → ℕ → Prop) (fits : slot < 2 ^ w)
    (cell : ∀ i m a, Inv i m a → i < 2 ^ w ∧
      m (BitVec.ofNat w slot) = some (.word (BitVec.ofNat w i)))
    (step : ∀ i m a, Inv (i + 1) m a → MemSpec body m (fun k m' ↦ Inv i m' (a + k + 4)))
    {N : ℕ} {m : Mem w} {a : ℕ} (start : Inv N m a) :
    MemSpec (BaselineAudit.whileCell slot body) m
      (fun k m' ↦ ∃ a', Inv 0 m' a' ∧ a' + 3 = a + k) := by
  intro tape cursor σ hσ; subst hσ
  have aux : ∀ (i a : ℕ) (σ : Store w), Inv i σ.memory a →
      σ.reg 6 = σ.memory (BitVec.ofNat w slot) →
      ∃ (k : ℕ) (out : Store w),
        Exec tape (.loop 6 (.seq body (loadRankArcControl 6 7 slot))) σ cursor k
          (.normal out cursor) ∧ Inv 0 out.memory (a + k - 1) ∧ 1 ≤ k := by
    intro i
    induction i with
    | zero =>
      intro a σ hI hr
      obtain ⟨-, hv⟩ := cell 0 _ a hI
      exact ⟨1, σ, Exec.loopExit (by rw [hr, hv]; simp), by simpa using hI, le_rfl⟩
    | succ i ih =>
      intro a σ hI hr
      obtain ⟨fi, hv⟩ := cell (i + 1) _ a hI
      have hz : BitVec.ofNat w (i + 1) ≠ 0 := ofNat_word_ne_zero (by omega) fi
      obtain ⟨k, s1, e1, hI1⟩ := step i _ a hI tape cursor σ rfl
      obtain ⟨-, hv'⟩ := cell i _ _ hI1
      obtain ⟨s2, e2, r6, m2, -⟩ := loadRankArcControl_exec (σ := s1) (tape := tape)
        (cursor := cursor) 6 7 fits hv'
      obtain ⟨k3, out, e3, post, k3pos⟩ := ih (a + k + 4) s2 (by rw [m2]; exact hI1)
        (by rw [r6, m2, hv'])
      refine ⟨(k + 2) + 2 + k3, out,
        Exec.loopNormal (by rw [hr, hv]) hz (Exec.seqNormal e1 e2) e3, ?_, by omega⟩
      rw [show a + ((k + 2) + 2 + k3) - 1 = a + k + 4 + k3 - 1 by omega]
      exact post
  obtain ⟨-, hv⟩ := cell N _ a start
  obtain ⟨s1, e1, r6, m1, -⟩ := loadRankArcControl_exec (σ := σ) (tape := tape)
    (cursor := cursor) 6 7 fits hv
  obtain ⟨k, out, e, post, kpos⟩ := aux N a s1 (by rw [m1]; exact start) (by rw [r6, m1, hv])
  exact ⟨2 + k, out, Exec.seqNormal e1 e, a + k - 1, post, by omega⟩

@[expose] public def q5Skip : Stmt := .prim (.wordConst 0 0)

public theorem q5Skip_spec {w : ℕ} {m : Mem w} (pos : 0 < 2 ^ w) : MemSpec q5Skip m (Writes 1 m) :=
  MemSpec.of_exec fun _ _ σ hσ ↦ ⟨_, Exec.wordConst 0 pos, by simp [hσ]⟩

syntax "q5_read" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| q5_read) => `(tactic| ((try simp only [Holds]); cell_read))
  | `(tactic| q5_read [$ls,*]) => `(tactic| ((try simp only [Holds]); cell_read [$ls,*]))

macro "q5_keeps" : tactic => `(tactic| (repeat (first
  | exact Keeps.refl _ _ _ _
  | assumption
  | refine Keeps.update ?_ (by omega) (by omega))))

macro "q5_same" : tactic => `(tactic| (repeat (first
  | exact Same.refl _ _ _
  | assumption
  | refine Same.update ?_ (by omega) (by omega))))

section members
variable {n : ℕ} (L : StaticData74 n)

@[expose] public def q5Pick (g : Fin L.G) (t : ℕ) : Option (Fin n) :=
  if h : L.groupStart g + t < n then
    (if L.member ⟨L.groupStart g + t, h⟩ ∈ L.bd then none
      else some (L.member ⟨L.groupStart g + t, h⟩))
  else none

@[expose] public def q5Interior (g : Fin L.G) (t : ℕ) : List (Fin n) :=
  (List.range t).filterMap (q5Pick L g)

public theorem q5Interior_zero (g : Fin L.G) : q5Interior L g 0 = [] := by
  simp [q5Interior]

public theorem q5Interior_succ (g : Fin L.G) (t : ℕ) :
    q5Interior L g (t + 1) = q5Interior L g t ++ (q5Pick L g t).toList := by
  unfold q5Interior
  rw [List.range_succ, List.filterMap_append]
  cases h : q5Pick L g t <;> simp [h]

public theorem q5Pick_some {g : Fin L.G} {t : ℕ} (h : L.groupStart g + t < n) {s : Fin n}
    (hs : s = L.member ⟨L.groupStart g + t, h⟩) (hb : s ∉ L.bd) : q5Pick L g t = some s := by
  unfold q5Pick
  rw [dif_pos h, ← hs, if_neg hb]

public theorem q5Pick_none {g : Fin L.G} {t : ℕ} (h : L.groupStart g + t < n)
    (hb : L.member ⟨L.groupStart g + t, h⟩ ∈ L.bd) : q5Pick L g t = none := by
  unfold q5Pick
  rw [dif_pos h, if_pos hb]

public theorem q5Pick_mem {g : Fin L.G} {t : ℕ} {s : Fin n} (h : q5Pick L g t = some s) :
    ∃ hlt : L.groupStart g + t < n, s = L.member ⟨L.groupStart g + t, hlt⟩ ∧ s ∉ L.bd := by
  unfold q5Pick at h
  split at h
  next hlt =>
    split at h
    next => exact absurd h (by simp)
    next hb =>
      refine ⟨hlt, (Option.some.inj h).symm, ?_⟩
      rw [← Option.some.inj h]; exact hb
  next => exact absurd h (by simp)

public theorem q5_bdIndexSucc_le (v : Fin n) : L.bdIndexSucc v ≤ L.B := by
  unfold StaticData74.bdIndexSucc
  split_ifs with h
  · have := (Classical.choose h).isLt; omega
  · omega

end members

@[expose] public def q5Locate : Stmt :=
  .seq (addConstCell 158 193 1)
  (.seq (bumpCell 157 227 158 17) (.seq (bumpCell 157 157 171 1) (.seq (derefWordCell 157 16 156)
  (.seq (bumpCell 157 227 158 18) (.seq (bumpCell 157 157 171 1) (.seq (derefWordCell 157 16 155)
  (.seq (bumpCell 156 156 155 1) (.seq (subCells 156 156 169)
  (.seq (bumpCell 157 227 158 3) (.seq (bumpCell 157 157 156 1) (.seq (derefWordCell 157 16 160)
  (.seq (bumpCell 157 227 158 2) (.seq (bumpCell 157 157 160 1)
    (derefWordCell 157 16 159))))))))))))))

@[expose] public def q5TargetInit : Stmt :=
  .seq (addConstCell 158 193 1)
  (.seq (bumpCell 157 227 158 18) (.seq (bumpCell 157 157 171 1) (derefWordCell 157 16 169)))

section locate
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

private theorem q5_static_reads {w : ℕ} {m : Mem w} (st : Static74 m ctx L) (g : Fin L.G) :
    Holds m 193 n ∧ Holds m 227 (3 * seg n) ∧
      Holds m (3 * seg n + 17 * (n + 1) + g + 16) (L.groupStart g) ∧
      Holds m (3 * seg n + 18 * (n + 1) + g + 16) (L.groupSize g) ∧
      (∀ t (h : t < n), Holds m (3 * seg n + 3 * (n + 1) + t + 16) (L.member ⟨t, h⟩)) ∧
      (∀ v : Fin n, Holds m (3 * seg n + 2 * (n + 1) + v + 16) (L.bdIndexSucc v)) := by
  obtain ⟨-, -, bS, -, -⟩ := static74_bases n
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  refine ⟨dn, ?_, ?_, ?_, fun t h ↦ ?_, fun v ↦ ?_⟩
  · have := db .staticData; rw [bS] at this; exact this
  · have := st.grpStart g
    rwa [bS, show 3 * seg n + stVec n 17 + (g : ℕ) = 3 * seg n + 17 * (n + 1) + g + 16 by
      unfold stVec; ring] at this
  · have := st.grpSize g
    rwa [bS, show 3 * seg n + stVec n 18 + (g : ℕ) = 3 * seg n + 18 * (n + 1) + g + 16 by
      unfold stVec; ring] at this
  · have := st.member ⟨t, h⟩
    rwa [bS, show 3 * seg n + stVec n 3 + t = 3 * seg n + 3 * (n + 1) + t + 16 by
      unfold stVec; ring] at this
  · have := st.bdIdx v
    rwa [bS, show 3 * seg n + stVec n 2 + (v : ℕ) = 3 * seg n + 2 * (n + 1) + v + 16 by
      unfold stVec; ring] at this

public theorem q5Locate_spec {w : ℕ} {m : Mem w} (st : Static74 m ctx L)
    (fitW : 256 * seg n ≤ 2 ^ w) {g : Fin L.G} {r : ℕ} (gCell : Holds m 171 g) (rCell : Holds m 169 r) (r1 : 1 ≤ r)
    (rle : r ≤ L.groupSize g) :
    MemSpec q5Locate m fun k m' ↦ ∃ h : L.groupStart g + (L.groupSize g - r) < n,
      Holds m' 160 (L.member ⟨_, h⟩) ∧
      Holds m' 159 (L.bdIndexSucc (L.member ⟨_, h⟩)) ∧
      Keeps 161 0 0 m m' ∧ Same 0 155 m m' ∧ k = 149 := by
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  obtain ⟨cN, -, gN⟩ := st.sizes
  have gsz := L.groupStart_add_groupSize_le g
  have gLt : (g : ℕ) < n := g.isLt.trans_le gN
  have pos : L.groupStart g + (L.groupSize g - r) < n := by omega
  set s := L.member ⟨_, pos⟩ with hs
  have sLt : (s : ℕ) < n := s.isLt
  obtain ⟨d193, d227, rgs, rgz, rmem, rbd⟩ := q5_static_reads st g
  have nsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  have big : 3 * seg n + 18 * (n + 1) + n + 16 < 4 * seg n := by nlinarith
  have rmem' := rmem _ pos
  have rbd' := rbd s
  unfold q5Locate
  mstep addConstCell_spec (a := n) d193
  mstep bumpCell_spec (mult := 17) (a := 3 * seg n) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := 3 * seg n + 17 * (n + 1)) (b := g) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := 3 * seg n + 17 * (n + 1) + g) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (mult := 18) (a := 3 * seg n) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := 3 * seg n + 18 * (n + 1)) (b := g) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := 3 * seg n + 18 * (n + 1) + g) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := L.groupStart g) (b := L.groupSize g) (by cell_read)
    (by cell_read)
  mstep subCells_spec (a := L.groupStart g + L.groupSize g) (b := r) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (mult := 3) (a := 3 * seg n) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := 3 * seg n + 3 * (n + 1))
    (b := L.groupStart g + L.groupSize g - r) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16)
    (p := 3 * seg n + 3 * (n + 1) + (L.groupStart g + L.groupSize g - r)) (by cell_read)
    (by rw [show L.groupStart g + L.groupSize g - r = L.groupStart g + (L.groupSize g - r)
      by omega]; cell_read)
  mstep bumpCell_spec (mult := 2) (a := 3 * seg n) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := 3 * seg n + 2 * (n + 1)) (b := s) (by cell_read)
    (by cell_read)
  mlast derefWordCell_spec (off := 16) (p := 3 * seg n + 2 * (n + 1) + s) (by cell_read)
    (by cell_read)
  refine ⟨pos, by q5_read, by q5_read, ?_, ?_, rfl⟩
  · q5_keeps
  · q5_same

public theorem q5TargetInit_spec {w : ℕ} {m : Mem w} (st : Static74 m ctx L)
    (fitW : 256 * seg n ≤ 2 ^ w) {g : Fin L.G} (gCell : Holds m 171 g) :
    MemSpec q5TargetInit m fun k m' ↦ Holds m' 169 (L.groupSize g) ∧
      (∀ i, i < 2 ^ w → i ≠ 157 → i ≠ 158 → i ≠ 169 →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ k = 46 := by
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  obtain ⟨cN, -, gN⟩ := st.sizes
  have gLt : (g : ℕ) < n := g.isLt.trans_le gN
  obtain ⟨d193, d227, -, rgz, -, -⟩ := q5_static_reads st g
  have nsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  have big : 3 * seg n + 18 * (n + 1) + n + 16 < 4 * seg n := by nlinarith
  unfold q5TargetInit
  mstep addConstCell_spec (a := n) d193
  mstep bumpCell_spec (mult := 18) (a := 3 * seg n) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := 3 * seg n + 18 * (n + 1)) (b := g) (by cell_read)
    (by cell_read)
  mlast derefWordCell_spec (off := 16) (p := 3 * seg n + 18 * (n + 1) + g) (by cell_read)
    (by cell_read)
  refine ⟨by q5_read, fun i fi a b c ↦ by cell_read, rfl⟩

end locate

@[expose] public def q5TargetBody (act : Stmt) : Stmt :=
  .seq q5Locate (.seq (iteCell 159 act q5Skip) (subConstCell 169 169 1))

@[expose] public def q5TargetLoop (act : Stmt) : Stmt :=
  .seq q5TargetInit (whileCell 169 (q5TargetBody act))

@[expose] public def Q5LocFrame {w : ℕ} (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → (i < 155 ∨ (161 ≤ i ∧ i ≠ 169)) → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

section loop
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5TargetLoop_spec {w : ℕ} {act : Stmt} {g : Fin L.G} {m : Mem w} {a0 : ℕ}
    (fitW : 256 * seg n ≤ 2 ^ w) (P : ℕ → Mem w → ℕ → Prop)
    (inv : ∀ t m a, P t m a → Static74 m ctx L ∧ Holds m 171 g)
    (frame : ∀ t m m' a, P t m a → Q5LocFrame m m' → P t m' a)
    (inter : ∀ t m a s, t < L.groupSize g → q5Pick L g t = some s → P t m a →
      Holds m 160 s → Holds m 169 (L.groupSize g - t) →
      MemSpec act m (fun k m' ↦ P (t + 1) m' (a + k + 163) ∧
        Holds m' 169 (L.groupSize g - t)))
    (bdry : ∀ t m a, t < L.groupSize g → q5Pick L g t = none → P t m a →
      P (t + 1) m (a + 163))
    (start : P 0 m a0) :
    MemSpec (q5TargetLoop act) m fun k m' ↦ ∃ a, P (L.groupSize g) m' a ∧ a + 49 = a0 + k := by
  have low := low_le_seg n
  obtain ⟨st0, g0⟩ := inv 0 m a0 start
  obtain ⟨-, bN, gN⟩ := st0.sizes
  have gsz := L.groupStart_add_groupSize_le g
  unfold q5TargetLoop
  refine MemSpec.bind (q5TargetInit_spec st0 fitW g0) ?_
  rintro k₁ m₁ ⟨c169, fr, rfl⟩
  have P1 : P 0 m₁ a0 := frame 0 m m₁ a0 start fun i fi hi ↦ fr i fi (by omega) (by omega)
    (by omega)
  refine MemSpec.mono (MemSpec.whileCell_acc
    (fun i m a ↦ i ≤ L.groupSize g ∧ P (L.groupSize g - i) m a ∧ Holds m 169 i) (by omega)
    ?_ ?_ (N := L.groupSize g) (a := a0) ⟨le_rfl, by simpa using P1, c169⟩) ?_
  · rintro i m a ⟨hi, -, hc⟩
    exact ⟨by omega, hc⟩
  · rintro i m a ⟨hi, hP, hc⟩
    obtain ⟨st, gc⟩ := inv _ _ _ hP
    unfold q5TargetBody
    refine MemSpec.bind (q5Locate_spec st fitW gc hc (by omega) hi) ?_
    rintro k₁ m₁ ⟨hpos, c160, c159, keep, same, rfl⟩
    have fr1 : Q5LocFrame m m₁ := by
      intro j fj hj
      rcases hj with hj | hj
      · exact same.read fj (Nat.zero_le _) hj
      · exact keep.read fj hj.1 (Or.inr (Nat.zero_le _))
    have P1 := frame _ _ _ _ hP fr1
    have k169 : m₁ (BitVec.ofNat w 169) = m (BitVec.ofNat w 169) :=
      keep.read (by omega) (by omega) (Or.inr (by omega))
    have c169₁ : Holds m₁ 169 (L.groupSize g - (L.groupSize g - (i + 1))) := by
      rw [show L.groupSize g - (L.groupSize g - (i + 1)) = i + 1 by omega, Holds, k169]
      exact hc
    refine MemSpec.bind (Q₁ := fun k m₂ ↦
      P (L.groupSize g - (i + 1) + 1) m₂ (a + k + 159) ∧ Holds m₂ 169 (i + 1)) ?_ ?_
    · by_cases hb : L.member ⟨_, hpos⟩ ∈ L.bd
      · have pick := q5Pick_none L hpos hb
        have nz : BitVec.ofNat w (L.bdIndexSucc (L.member ⟨_, hpos⟩)) ≠ 0 :=
          ofNat_word_ne_zero (L.bdIndexSucc_pos_iff.mpr hb) (by
            have := q5_bdIndexSucc_le L (L.member ⟨_, hpos⟩); omega)
        refine MemSpec.iteCell_nonzero c159 nz (MemSpec.mono (q5Skip_spec (by omega)) ?_)
        rintro k m₂ ⟨rfl, rfl⟩
        refine ⟨?_, by rw [Holds, k169]; exact hc⟩
        rw [show a + (1 + 3) + 159 = a + 163 by omega]
        exact bdry _ _ _ (by omega) pick P1
      · have pick := q5Pick_some L hpos rfl hb
        have z : BitVec.ofNat w (L.bdIndexSucc (L.member ⟨_, hpos⟩)) = 0 := by
          rw [L.bdIndexSucc_of_not_mem hb]; rfl
        have c159z : m₁ (BitVec.ofNat w 159) = some (.word 0) := by rw [← z]; exact c159
        refine MemSpec.iteCell_zero c159z (MemSpec.mono (inter _ _ _ _ (by omega) pick P1 c160
          c169₁) ?_)
        rintro k m₂ ⟨hP2, hc2⟩
        refine ⟨by rw [show a + (k + 4) + 159 = a + k + 163 by omega]; exact hP2, ?_⟩
        rw [show L.groupSize g - (L.groupSize g - (i + 1)) = i + 1 by omega] at hc2
        exact hc2
    · rintro k₂ m₂ ⟨hP2, hc2⟩
      refine MemSpec.mono (subConstCell_spec (a := i + 1) (k := 1) hc2 (by omega) (by omega)
        (by omega)) ?_
      rintro k₃ m₃ ⟨rfl, rfl⟩
      refine ⟨by omega, ?_, by q5_read [Nat.add_sub_cancel]⟩
      have e : L.groupSize g - i = L.groupSize g - (i + 1) + 1 := by omega
      rw [e, show a + (149 + (k₂ + 6)) + 4 = a + k₂ + 159 by omega]
      exact frame _ _ _ _ hP2 fun j fj hj ↦ by cell_read
  · rintro k m' ⟨a', ⟨-, hP, -⟩, hk⟩
    exact ⟨a', by simpa using hP, by omega⟩

end loop

public theorem runsBefore_append_full (xs ys : List (List (ℕ × ℕ))) :
    runsBefore (xs ++ ys) (xs ++ ys).length = runsBefore xs xs.length + (ys.map List.length).sum := by
  rw [runsBefore_length, runsBefore_length, List.map_append, List.sum_append]

public theorem q5_forall₂_sum_le {α : Type*} {P : α → List (ℕ × ℕ) → Prop} {D : ℕ} :
    ∀ {ss : List α} {blk : List (List (ℕ × ℕ))},
      List.Forall₂ (fun s r ↦ P s r ∧ r.length ≤ D) ss blk → (blk.map List.length).sum ≤ blk.length * D
  | _, _, .nil => by simp
  | _, _, .cons h rest => by
    have := q5_forall₂_sum_le rest
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith [h.2]

public theorem q5Interior_length_mono {n : ℕ} (L : StaticData74 n) (g : Fin L.G) {t t' : ℕ}
    (h : t ≤ t') : (q5Interior L g t).length ≤ (q5Interior L g t').length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [q5Interior_succ, List.length_append]
    omega

public theorem q5Interior_succ_some {n : ℕ} (L : StaticData74 n) (g : Fin L.G) {t : ℕ} {s : Fin n}
    (h : q5Pick L g t = some s) : q5Interior L g (t + 1) = q5Interior L g t ++ [s] := by
  rw [q5Interior_succ, h]; rfl

public theorem q5Interior_succ_none {n : ℕ} (L : StaticData74 n) (g : Fin L.G) {t : ℕ}
    (h : q5Pick L g t = none) : q5Interior L g (t + 1) = q5Interior L g t := by
  rw [q5Interior_succ, h]; simp

public theorem q5_cache_of_same {w base lo : ℕ} {m m' : Mem w} {depth : ℕ}
    {cache : RankThresholdTree RankArcCacheNode depth} {X : Set ℕ}
    (h : ∀ mutable : Set ℕ, Disjoint mutable X → RankArcPackedTreeMemory mutable m base cache)
    (s : Same lo (2 ^ w) m m') (hX : X ⊆ Ici lo) :
    ∀ mutable : Set ℕ, Disjoint mutable X → RankArcPackedTreeMemory mutable m' base cache := by
  intro mutable d
  have dM : Disjoint (mutable ∪ Iio lo) X := by
    refine Set.disjoint_union_left.mpr ⟨d, ?_⟩
    refine Set.disjoint_left.mpr fun a ha hb ↦ ?_
    have := hX hb
    simp only [mem_Iio] at ha
    simp only [mem_Ici] at this
    omega
  refine ((h _ dM).congr ?_).mono Set.subset_union_left
  intro a fa ha
  have : lo ≤ a := by
    by_contra c
    exact ha (Or.inr (by simp only [mem_Iio]; omega))
  exact s.read fa this fa

public theorem target74Cache_cell {n : ℕ} (point : Fin n → ℝ × ℝ) (xs : List ((ℕ × ℕ) × Fin n))
    (D o : ℕ) {q q' : ℝ × ℝ} (h : halfUnitCell q = halfUnitCell q') :
    target74Cache point xs D o q = target74Cache point xs D o q' := by
  unfold target74Cache target74Slab
  rw [h]

@[expose] public def Q3Contract (C ε : ℝ) : Prop :=
  ∀ {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
      {m : Mem (wordWidth 96 n)} {s : Fin n} {o : ℕ} {g' : Fin L.G}
      {row : Fin n → List (ℕ × ℕ)} {D height cb b k : ℕ} {prev : Fin n → Set (Fin n)}
      {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows : List (List (ℕ × ℕ))},
      Target74Hyps m ctx L s o g' row D height cb →
      (∀ v, L.grpOf v = g' → LocalRuns order ground (prev v) (row v)) → ground.card ≤ D →
      RowListBuild74 m b k rows → rows.length < k → regionBase n .bfsWork ≤ b →
      b + k + 1 + 3 * (runsBefore rows rows.length + D) ≤ regionBase n .query →
      Holds m 163 b → Holds m 164 k → Holds m 165 rows.length →
      MemSpec query74Target m fun c m' ↦
        Target74Post m m' ctx L s o g' row D b k rows prev order ground C ε c

@[expose] public noncomputable def q5RunCost (C ε : ℝ) (n : ℕ) (blk : List (List (ℕ × ℕ))) : ℝ :=
  (blk.map fun r ↦ C * (n : ℝ) ^ ε * ((r.length : ℝ) + 1) + 200 * ((r.length : ℝ) + 1)).sum

public theorem q5RunCost_nil (C ε : ℝ) (n : ℕ) : q5RunCost C ε n [] = 0 := by simp [q5RunCost]

public theorem q5RunCost_snoc (C ε : ℝ) (n : ℕ) (blk : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) :
    q5RunCost C ε n (blk ++ [r]) =
      q5RunCost C ε n blk + (C * (n : ℝ) ^ ε * ((r.length : ℝ) + 1) + 200 * ((r.length : ℝ) + 1)) := by
  simp [q5RunCost]

@[expose] public def Q5Row {n : ℕ} (ctx : Section74Context n) (prev : Fin n → Set (Fin n))
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (o : ℕ) (s : Fin n)
    (r : List (ℕ × ℕ)) : Prop :=
  LocalRuns order ground
    (pieceTyped ctx.graph ctx.kind prev (offsetType74 (halfUnitCell (ctx.point s)) o) s) r

section offTargets
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5_static_of_same {m0 m : Mem (wordWidth 96 n)} (st : Static74 m0 ctx L) {top : ℕ}
    (s1 : Same 170 cstackBase m0 m) (s2 : Same (regionBase n .input) top m0 m)
    (htop : regionBase n .bfsWork ≤ top) : Static74 m ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  exact st.of_same (by omega) (s1.mono (by unfold low74Dir; omega) le_rfl)
    (s2.mono le_rfl (by omega)) (s2.mono (by omega) (by omega))

@[expose] public def Q5OffInv (C ε : ℝ) (m0 : Mem (wordWidth 96 n)) (ctx : Section74Context n)
    (L : StaticData74 n) (g : Fin L.G) (o D bT kT : ℕ) (prev : Fin n → Set (Fin n))
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (rows0 : List (List (ℕ × ℕ)))
    (t : ℕ) (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  ∃ blk : List (List (ℕ × ℕ)),
    List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground o s r ∧ r.length ≤ D)
      (q5Interior L g t) blk ∧
    RowListBuild74 m bT kT (rows0 ++ blk) ∧ Holds m 165 (rows0.length + blk.length) ∧
    Same 161 165 m0 m ∧ Same 166 169 m0 m ∧ Same 170 cstackBase m0 m ∧
    Same (regionBase n .input) (bT + rows0.length + 1) m0 m ∧
    Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blk.map List.length).sum))
      (regionBase n .query) m0 m ∧
    Same (regionBase n .build) (2 ^ wordWidth 96 n) m0 m ∧
    (a : ℝ) ≤ q5RunCost C ε n blk + 163 * t

public theorem q5OffTargets_spec {C ε : ℝ} (rep : Q3Contract C ε) {m0 : Mem (wordWidth 96 n)}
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
    (hCell : Holds m0 168 (Nat.clog 2 (6 * n ^ 2 + 1))) :
    MemSpec (q5TargetLoop query74Target) m0 fun k m ↦ ∃ blk : List (List (ℕ × ℕ)),
      List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground o s r ∧ r.length ≤ D)
        (q5Interior L g (L.groupSize g)) blk ∧
      RowListBuild74 m bT kT (rows0 ++ blk) ∧ Holds m 165 (rows0.length + blk.length) ∧
      Same 161 165 m0 m ∧ Same 166 169 m0 m ∧ Same 170 cstackBase m0 m ∧
      Same (regionBase n .input) (bT + rows0.length + 1) m0 m ∧
      Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blk.map List.length).sum))
        (regionBase n .query) m0 m ∧
      Same (regionBase n .build) (2 ^ wordWidth 96 n) m0 m ∧
      (k : ℝ) ≤ q5RunCost C ε n blk + 163 * L.groupSize g + 49 := by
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
  have gsz := L.groupStart_add_groupSize_le g
  refine MemSpec.mono (q5TargetLoop_spec (ctx := ctx) (L := L) (g := g) (a0 := 0) fitW
    (Q5OffInv C ε m0 ctx L g o D bT kT prev order ground rows0) ?_ ?_ ?_ ?_ ?_) ?_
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
    rintro t m a s ht pick ⟨blk, fa, lst, c165, s1, s2, s3, sIn, sQ, sB, clk⟩ c160 c169
    obtain ⟨hlt, hs, hbd⟩ := q5Pick_mem L pick
    have grp : L.grpOf s = g := by
      rw [hs]
      exact (st.valid.member_grpOf_eq_iff g _).mpr ⟨by simp, by simp; omega⟩
    have stm := q5_static_of_same st s3 sIn (by omega)
    have blkLen := fa.length_eq
    have intLt : (q5Interior L g t).length + 1 ≤ (q5Interior L g (L.groupSize g)).length := by
      have := q5Interior_length_mono L g (show t + 1 ≤ L.groupSize g by omega)
      rw [q5Interior_succ_some L g pick, List.length_append] at this
      simpa using this
    have sumLe := q5_forall₂_sum_le fa
    have rd (i v : ℕ) (h : Holds m0 i v) (li : 161 ≤ i) (ui : i < 169) (ni : i ≠ 165) :
        Holds m i v := by
      rcases Nat.lt_or_ge i 165 with c | c
      · exact h.of_same s1 (by omega) li c
      · exact h.of_same s2 (by omega) (by omega) ui
    have H : Target74Hyps m ctx L s o g' row D (Nat.clog 2 (6 * n ^ 2 + 1)) cb :=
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
    have rbEq := runsBefore_append_full rows0 blk
    have mulLe : (blk.length + 1) * D ≤ (q5Interior L g (L.groupSize g)).length * D :=
      Nat.mul_le_mul_right _ (by omega)
    refine MemSpec.mono (rep H stored big lst (by simp only [List.length_append]; omega) listLow
      (by rw [rbEq]; rw [Nat.succ_mul] at mulLe; omega) (rd _ _ bCell (by omega) (by omega) (by omega))
      (rd _ _ kCell (by omega) (by omega) (by omega))
      (by rw [List.length_append]; exact c165)) ?_
    rintro c m' ⟨runs, rl, lst', typ, c165', -, s160, s166, sIn', sQ', sB', -, -, cost⟩
    refine ⟨⟨blk ++ [runs], ?_, by rw [← List.append_assoc]; exact lst', ?_,
      s1.trans (s160.mono (by omega) le_rfl), s2.trans (s166.mono le_rfl (by unfold cstackBase; omega)),
      s3.trans (s166.mono (by omega) le_rfl),
      sIn.trans (sIn'.mono le_rfl (by simp only [List.length_append]; omega)), ?_,
      sB.trans sB', ?_⟩, ?_⟩
    · rw [q5Interior_succ_some L g pick]
      exact List.rel_append fa (List.Forall₂.cons ⟨typ, rl⟩ List.Forall₂.nil)
    · simp only [List.length_append, List.length_cons, List.length_nil] at c165' ⊢
      rw [show rows0.length + (blk.length + (0 + 1)) = rows0.length + blk.length + 1 by omega]
      exact c165'
    · rw [rbEq] at sQ'
      refine (sQ.mono (by simp only [List.map_append, List.sum_append]; omega) le_rfl).trans ?_
      refine sQ'.mono (by simp only [List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]; omega) le_rfl
    · rw [q5RunCost_snoc]
      push_cast
      push_cast at cost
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
    refine ⟨[], by rw [q5Interior_zero]; exact List.Forall₂.nil, by simpa using list,
      by simpa using rCell, Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _,
      by simpa using Same.refl _ _ _, Same.refl _ _ _, by simp [q5RunCost_nil]⟩
  · rintro k m ⟨a, ⟨blk, fa, lst, c165, s1, s2, s3, sIn, sQ, sB, clk⟩, hk⟩
    refine ⟨blk, fa, lst, c165, s1, s2, s3, sIn, sQ, sB, ?_⟩
    have : (k : ℝ) = (a : ℝ) + 49 := by exact_mod_cast (by omega : k = a + 49)
    rw [this]
    linarith

end offTargets

@[expose] public def q5RecBase (n : ℕ) : ℕ := regionBase n .build + seg n / 16

@[expose] public def q5RecBaseProg (dst scr : ℕ) : Stmt :=
  .seq (halveCell scr 195) (.seq (halveCell scr scr) (.seq (halveCell scr scr)
    (.seq (halveCell scr scr) (bumpCell dst 248 scr 1))))

public theorem q5RecBaseProg_spec {w n Δ dst scr : ℕ} {m : Mem w} (dir : Dir74 m n Δ)
    (fitW : 256 * seg n ≤ 2 ^ w) (hd : dst < 192) (hs : scr < 192) (hds : dst ≠ scr) :
    MemSpec (q5RecBaseProg dst scr) m fun k m' ↦ Holds m' dst (q5RecBase n) ∧
      (∀ i, i < 2 ^ w → i ≠ dst → i ≠ scr → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
      k = 32 := by
  obtain ⟨-, -, ds, -, db⟩ := dir
  have d195 : Holds m 195 (seg n) := ds
  have d248 : Holds m 248 (regionBase n .build) := db .build
  have low := low_le_seg n
  have e : regionBase n .build + 1 * (seg n / 2 / 2 / 2 / 2) = q5RecBase n := by
    unfold q5RecBase; omega
  unfold q5RecBaseProg
  mstep halveCell_spec (a := seg n) d195
  mstep halveCell_spec (a := seg n / 2) (by cell_read)
  mstep halveCell_spec (a := seg n / 2 / 2) (by cell_read)
  mstep halveCell_spec (a := seg n / 2 / 2 / 2) (by cell_read)
  mlast bumpCell_spec (mult := 1) (a := regionBase n .build) (b := seg n / 2 / 2 / 2 / 2)
    (by cell_read) (by cell_read)
  refine ⟨by rw [← e]; q5_read, fun i fi a b ↦ by cell_read, rfl⟩

@[expose] public def q5Gather : Stmt :=
.seq (addConstCell 158 193 1) (.seq (bumpCell 157 227 158 8) (.seq (bumpCell 157 157 173 1)  (.seq (derefWordCell 157 16 133) (.seq (copyWordCell 174 132) (.seq (copyWordCell 173 141)  (.seq (q5RecBaseProg 142 152) (query74Records 128)))))))

section gather
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5RecBase_room (n N : ℕ) (count : 2 * N ≤ n ^ 2 + 3 * n) :
    regionBase n .build + (2 * N + 2) ≤ q5RecBase n ∧
      q5RecBase n + 4 * N ≤ regionBase n .build + seg n / 8 ∧
      regionBase n .build + seg n / 8 < regionBase n .cache ∧
      q5RecBase n + 4 * N < 25 * seg n ∧ regionBase n .sort + seg n ≤ regionBase n .views ∧
      regionBase n .views + seg n ≤ regionBase n .build := by
  obtain ⟨-, -, -, -, -, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have quad := quadratic_le_seg n
  have nsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  have hS : regionBase n .sort = 7 * seg n := rfl
  have hV : regionBase n .views = 8 * seg n := rfl
  unfold q5RecBase
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

public theorem q5Gather_spec {w : ℕ} {m : Mem w} (st : Static74 m ctx L)
    (fitW : 256 * seg n ≤ 2 ^ w) {g : Fin L.G}
    {p : Fin L.count} {row : Fin n → List (ℕ × ℕ)} {bS : ℕ}
    (hp : ∀ v, L.grpOf v = g → L.pieceOf v = p) (list : RowList74 m bS (L.pieceRows74 p row))
    (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ regionBase n .build)
    (count : 2 * (L.groupRecords74 g row).length ≤ n ^ 2 + 3 * n)
    (c140 : Holds m 140 g) (c173 : Holds m 173 p) (c174 : Holds m 174 bS) :
    MemSpec q5Gather m fun k m' ↦
      CacheRecordWords m' recStart74 recStop74 (recCenter74 ctx.point) (q5RecBase n)
        (L.groupRecords74 g row) ∧
      Holds m' 143 (L.groupRecords74 g row).length ∧
      Keeps 159 (q5RecBase n) (q5RecBase n + 4 * (L.groupRecords74 g row).length) m m' ∧
      Static74 m' ctx L ∧ RowList74 m' bS (L.pieceRows74 p row) ∧
      k ≤ 78 * (L.groupRecords74 g row).length + 117 * L.groupSize g + 181 := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n

  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have nsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  obtain ⟨room1, room2, room3, room4, room5, room6⟩ :=
    q5RecBase_room n (L.groupRecords74 g row).length count
  obtain ⟨cN, -, -⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  obtain ⟨d193, d227, -, -, -, -⟩ := q5_static_reads st ⟨0, by
    obtain ⟨v, -⟩ := st.valid.grp_surj g; exact Nat.lt_of_le_of_lt (Nat.zero_le _) g.isLt⟩
  have big : 3 * seg n + 8 * (n + 1) + n + 16 < 4 * seg n := by nlinarith
  have rps : Holds m (3 * seg n + 8 * (n + 1) + p + 16) (L.piece p).card := by
    have := st.pSize p
    rwa [bS', show 3 * seg n + stVec n 8 + (p : ℕ) = 3 * seg n + 8 * (n + 1) + p + 16 by
      unfold stVec; ring] at this
  have hV : regionBase n .views = 8 * seg n := rfl
  unfold q5Gather
  mstep addConstCell_spec (a := n) d193

  mstep bumpCell_spec (mult := 8) (a := 3 * seg n) (b := n + 1)
    (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := 3 * seg n + 8 * (n + 1)) (b := p) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := 3 * seg n + 8 * (n + 1) + p) (by cell_read)
    (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w bS) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w (p : ℕ)) (by cell_read)
  refine MemSpec.bind (q5RecBaseProg_spec (Dir74.of_same st.dirs.dir
    (fun i fi li ui ↦ by unfold low74Dir at li; cell_read) (by unfold cstackBase; omega))
    fitW (dst := 142) (scr := 152)
    (by omega) (by omega) (by omega)) ?_
  rintro k₁ m₁ ⟨c142, fr1, rfl⟩
  have keep₀ : ∀ i, i < 2 ^ w → 159 ≤ i → m₁ (BitVec.ofNat w i) =
      m (BitVec.ofNat w i) := by
    intro i fi hi
    rw [fr1 i fi (by omega) (by omega)]
    cell_read
  have same₁ : Same 159 (2 ^ w) m m₁ := fun i fi li _ ↦ keep₀ i fi li
  have st₁ : Static74 m₁ ctx L := st.of_same (by omega) (same₁.mono (by unfold low74Dir; omega)
    (by unfold cstackBase; omega)) (same₁.mono (by omega) (by omega))
    (same₁.mono (by omega) (by omega))
  have list₁ : RowList74 m₁ bS (L.pieceRows74 p row) :=
    RowList74.of_same list (same₁.mono (by omega) (by omega))
  have r132 : Holds m₁ 132 bS := by rw [Holds, fr1 132 (by omega) (by omega) (by omega)]; q5_read
  have r133 : Holds m₁ 133 (L.piece p).card := by
    rw [Holds, fr1 133 (by omega) (by omega) (by omega)]; q5_read
  have r140 : Holds m₁ 140 g := by rw [Holds, fr1 140 (by omega) (by omega) (by omega)]; q5_read
  have r141 : Holds m₁ 141 p := by rw [Holds, fr1 141 (by omega) (by omega) (by omega)]; q5_read
  refine MemSpec.mono (query74Records_spec (C := 128) st₁ hp list₁ (by unfold low74Dir; omega)
    (by unfold cstackBase; omega) (by omega) (by unfold q5RecBase; omega) (by omega)
    r132 r133 r140 r141 c142) ?_
  rintro k m' ⟨recs, -, c143, keep, -, st', list', cost⟩
  refine ⟨recs, c143, ?_, st', list', by omega⟩
  intro i fi ci wi
  rcases Nat.lt_or_ge i 159 with c | c
  · omega
  · rw [keep.read fi (by omega) wi, keep₀ i fi c]

end gather

@[expose] public def q5OffTail1 : Stmt :=
  .seq (q5RecBaseProg 144 152) (.seq (copyWordCell 175 145) (.seq (copyWordCell 248 146)
  (.seq (query74DenseProgram 128) (.seq (subConstCell 154 147 1) (.seq (copyWordCell 154 167)
  (.seq (copyWordCell 248 166) (copyWordCell 143 153)))))))

@[expose] public def q5OffTail2 : Stmt :=
  .seq q5TargetInit (.seq q5Locate (.seq (q5RecBaseProg 152 156) (.seq (copyWordCell 152 155)
    (.seq query74Project cacheBuild74))))

section tail
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5OffTail1_spec {w : ℕ} {m : Mem w} (st : Static74 m ctx L)
    (fitW : 256 * seg n ≤ 2 ^ w) (digits : 3 * Nat.clog 2 (n + 2) ≤ w)
    {xs : List ((ℕ × ℕ) × Fin n)} {D : ℕ} (Dle : D ≤ n)
    (domain : ∀ r ∈ xs, recStart74 r ≤ D ∧ recStop74 r ≤ D)
    (count : 2 * xs.length ≤ n ^ 2 + 3 * n)
    (recs : CacheRecordWords m recStart74 recStop74 (recCenter74 ctx.point) (q5RecBase n) xs)
    (c143 : Holds m 143 xs.length) (c175 : Holds m 175 D) :
    MemSpec q5OffTail1 m fun k m' ↦
      CacheRecordWords m' (rankCutIndex (target74Cuts xs D) ∘ recStart74)
        (rankCutIndex (target74Cuts xs D) ∘ recStop74) (recCenter74 ctx.point) (q5RecBase n) xs ∧
      (∀ i < (target74Cuts xs D).card,
        Holds m' (regionBase n .build + i) (rankCutValue (target74Cuts xs D) i)) ∧
      Holds m' 153 xs.length ∧ Holds m' 154 (target74Len xs D) ∧
      Holds m' 166 (regionBase n .build) ∧ Holds m' 167 (target74Len xs D) ∧
      Same 160 166 m m' ∧ Keeps 168 (regionBase n .sort) (q5RecBase n + 4 * xs.length) m m' ∧
      Same (regionBase n .sort + 6 * (2 * xs.length + 2) + 6) (regionBase n .build) m m' ∧
      Static74 m' ctx L ∧
      k ≤ 229 * (2 * xs.length + 3) * (3 * Nat.clog 2 (n + 2) + 1) + 350 * xs.length + 460 := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have nsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  have hSort : regionBase n .sort = 7 * seg n := rfl
  obtain ⟨room1, room2, room3, room4, room5, room6⟩ := q5RecBase_room n xs.length count
  obtain ⟨keyRoom, -⟩ := query74Dense_room Dle count
  have dir := st.dirs.dir
  obtain ⟨-, dc, -, -, db⟩ := dir
  have d194 : Holds m 194 (Nat.clog 2 (n + 2)) := dc
  have d231 : Holds m 231 (regionBase n .sort) := db .sort
  have d248 : Holds m 248 (regionBase n .build) := db .build
  unfold q5OffTail1
  refine MemSpec.bind (q5RecBaseProg_spec st.dirs.dir fitW (dst := 144) (scr := 152) (by omega) (by omega)
    (by omega)) ?_
  rintro k₁ m₁ ⟨c144, fr1, rfl⟩
  have rd1 (i v : ℕ) (h : Holds m i v) (fi : i < 2 ^ w) (h1 : i ≠ 144) (h2 : i ≠ 152) :
      Holds m₁ i v := by rw [Holds, fr1 i fi h1 h2]; exact h
  have r143 := rd1 143 _ c143 (by omega) (by omega) (by omega)
  have r175 := rd1 175 _ c175 (by omega) (by omega) (by omega)
  have r194 := rd1 194 _ d194 (by omega) (by omega) (by omega)
  have r231 := rd1 231 _ d231 (by omega) (by omega) (by omega)
  have r248 := rd1 248 _ d248 (by omega) (by omega) (by omega)
  have recs₁ : CacheRecordWords m₁ recStart74 recStop74 (recCenter74 ctx.point) (q5RecBase n) xs :=
    CacheRecordWords.of_same (fun i fi li ui ↦ fr1 i fi (by unfold q5RecBase at li; omega)
      (by unfold q5RecBase at li; omega)) (by omega) recs
  mstep copyWordCell_spec (v := BitVec.ofNat w D) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w (regionBase n .build)) (by cell_read)
  have recs₂ := CacheRecordWords.of_same (m' := cellUpdate (cellUpdate m₁ 145
    (.word (BitVec.ofNat w D))) 146 (.word (BitVec.ofNat w (regionBase n .build))))
    (fun i fi li ui ↦ by unfold q5RecBase at li; cell_read) (by omega) recs₁
  refine MemSpec.bind (query74Dense_spec (C := 128) (S := regionBase n .sort)
    (cb := regionBase n .build) (ℓ := Nat.clog 2 (n + 2)) rfl (by unfold low74Dir; omega)
    (by unfold cstackBase; omega) (by omega) room1 (by omega) digits keyRoom domain recs₂
    (by q5_read) (by q5_read) (by q5_read) (by q5_read) (show Holds _ 194 _ by q5_read)
    (show Holds _ 231 _ by q5_read)) ?_
  rintro k₃ m₃ ⟨recs₃, c147, cuts₃, same14, same0, keep3, sameA, sameB, cost3⟩
  have term : D ∈ target74Cuts xs D := denseCuts74_terminal
  have lenEq : target74Len xs D + 1 = (target74Cuts xs D).card :=
    rankCutIndex_add_one_eq_card term fun c hc ↦ target74Cuts_le domain hc
  have k3r (i : ℕ) (fi : i < 2 ^ w) (li : 160 ≤ i) (ui : i < regionBase n .sort) :
      m₃ (BitVec.ofNat w i) = cellUpdate (cellUpdate m₁ 145 (.word (BitVec.ofNat w D))) 146
        (.word (BitVec.ofNat w (regionBase n .build))) (BitVec.ofNat w i) :=
    keep3.read fi li (Or.inl ui)
  have r143' : Holds m₃ 143 xs.length := by
    rw [Holds, same14.read (by omega) (by omega) (by omega)]; q5_read
  have r248' : Holds m₃ 248 (regionBase n .build) := by
    rw [Holds, k3r 248 (by omega) (by omega) (by omega)]; q5_read
  have c147' : Holds m₃ 147 (target74Cuts xs D).card := c147
  mstep subConstCell_spec (a := (target74Cuts xs D).card) (k := 1) c147' (by omega) (by omega)
    (by omega) (by omega)
  mstep copyWordCell_spec (v := BitVec.ofNat w ((target74Cuts xs D).card - 1)) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w (regionBase n .build)) (by cell_read)
  mlast copyWordCell_spec (v := BitVec.ofNat w xs.length) (by cell_read)
  have e1 : (target74Cuts xs D).card - 1 = target74Len xs D := by omega
  have k3all : ∀ i, i < 2 ^ w → 168 ≤ i → (i < regionBase n .sort ∨
      q5RecBase n + 4 * xs.length ≤ i) → m₃ (BitVec.ofNat w i) = m (BitVec.ofNat w i) := by
    intro i fi li wi
    rw [keep3.read fi (by omega) wi]
    rcases wi with wi | wi
    · cell_read [fr1 i fi (by omega) (by omega)]
    · have : i ≠ 145 ∧ i ≠ 146 := ⟨by omega, by omega⟩
      rw [cellUpdate_other _ _ fi (by omega) this.2, cellUpdate_other _ _ fi (by omega) this.1,
        fr1 i fi (by omega) (by omega)]
  refine ⟨CacheRecordWords.of_same (fun i fi li ui ↦ by unfold q5RecBase at li; cell_read)
      (by omega) recs₃,
    fun i hi ↦ by
      have := cuts₃ i hi
      have : (target74Cuts xs D).card ≤ 2 * xs.length + 2 := denseCuts74_card
      q5_read,
    by q5_read, by rw [← e1]; q5_read, by q5_read, by rw [← e1]; q5_read, ?_, ?_, ?_, ?_, by omega⟩
  · intro i fi li ui
    have h3 : m₃ (BitVec.ofNat w i) = m (BitVec.ofNat w i) := by
      rw [k3r i fi li (by omega)]
      cell_read [fr1 i fi (by omega) (by omega)]
    cell_read [h3]
  · intro i fi ci wi
    have : i ≠ 153 ∧ i ≠ 154 ∧ i ≠ 166 ∧ i ≠ 167 := ⟨by omega, by omega, by omega, by omega⟩
    rw [cellUpdate_other _ _ fi (by omega) this.1, cellUpdate_other _ _ fi (by omega) this.2.2.1,
      cellUpdate_other _ _ fi (by omega) this.2.2.2, cellUpdate_other _ _ fi (by omega) this.2.1]
    exact k3all i fi ci wi
  · intro i fi li ui
    have h3 : m₃ (BitVec.ofNat w i) = m (BitVec.ofNat w i) := by
      rw [sameA.read fi li ui]
      have : i ≠ 145 ∧ i ≠ 146 := ⟨by omega, by omega⟩
      rw [cellUpdate_other _ _ fi (by omega) this.2, cellUpdate_other _ _ fi (by omega) this.1,
        fr1 i fi (by omega) (by omega)]
    cell_read [h3]
  · refine st.of_keeps_above (c := 168) (lo := regionBase n .sort)
      (hi := q5RecBase n + 4 * xs.length) (by omega) ?_ (by unfold low74Dir; omega) (by omega)
    intro i fi ci wi
    have : i ≠ 153 ∧ i ≠ 154 ∧ i ≠ 166 ∧ i ≠ 167 := ⟨by omega, by omega, by omega, by omega⟩
    rw [cellUpdate_other _ _ fi (by omega) this.1, cellUpdate_other _ _ fi (by omega) this.2.2.1,
      cellUpdate_other _ _ fi (by omega) this.2.2.2, cellUpdate_other _ _ fi (by omega) this.2.1]
    exact k3all i fi ci wi

public theorem q5_groupSize_pos {point : Fin n → ℝ × ℝ} {Δ : ℕ} (h : L.Valid point Δ)
    (g : Fin L.G) : 1 ≤ L.groupSize g := by
  obtain ⟨v, hv⟩ := h.grp_surj g
  unfold StaticData74.groupSize
  exact Finset.card_pos.mpr ⟨v, by simp [hv]⟩

public theorem q5OffTail2_spec {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L)
    {g g' : Fin L.G} {o : ℕ} (h12 : o ≠ 12)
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
    (jCell : m (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ))) :
    MemSpec q5OffTail2 m fun k m' ↦ ∃ s0 : Fin n, L.grpOf s0 = g ∧
      (∀ mutable : Set ℕ,
        Disjoint mutable (Ico (regionBase n .cache) (regionBase n .cache + cacheCells n)) →
        RankArcPackedTreeMemory mutable m' (regionBase n .cache)
          (target74Cache ctx.point (L.groupRecords74 g' row) D o (ctx.point s0))) ∧
      Keeps 170 (q5RecBase n) (segBase n 27) m m' ∧ Same 161 169 m m' ∧ Static74 m' ctx L ∧
      k ≤ 101 * (L.groupRecords74 g' row).length + 399 +
        cacheBuild74Cost 300 (target74Start (L.groupRecords74 g' row) D)
          (target74Stop (L.groupRecords74 g' row) D)
          (target74Center ctx.point (L.groupRecords74 g' row) o) (target74Radius o)
          (target74Slab o (ctx.point s0)).1 (target74Slab o (ctx.point s0)).2
          (target74Len (L.groupRecords74 g' row) D)
          (List.finRange (L.groupRecords74 g' row).length) := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have h27 : segBase n 27 = 27 * seg n := rfl
  obtain ⟨room1, room2, room3, room4, room5, room6⟩ :=
    q5RecBase_room n (L.groupRecords74 g' row).length count
  have gzpos := q5_groupSize_pos st.valid g
  unfold q5OffTail2
  refine MemSpec.bind (q5TargetInit_spec st fitW c171) ?_
  rintro k₁ m₁ ⟨c169, fr1, rfl⟩
  have same₁ : ∀ i, i < 2 ^ wordWidth 96 n → (i < 157 ∨ (159 ≤ i ∧ i ≠ 169)) →
      m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) :=
    fun i fi hi ↦ fr1 i fi (by omega) (by omega) (by omega)
  have st₁ : Static74 m₁ ctx L := st.of_same (by omega)
    (fun i fi li ui ↦ same₁ i fi (by unfold low74Dir at li; omega))
    (fun i fi li ui ↦ same₁ i fi (by omega)) (fun i fi li ui ↦ same₁ i fi (by omega))
  have c171₁ : Holds m₁ 171 g := by rw [Holds, same₁ 171 (by omega) (by omega)]; exact c171
  refine MemSpec.bind (q5Locate_spec st₁ fitW c171₁ c169 gzpos le_rfl) ?_
  rintro k₂ m₂ ⟨hpos, c160, -, keep2, same2, rfl⟩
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
  refine MemSpec.bind (q5RecBaseProg_spec dir₂ fitW (dst := 152) (scr := 156) (by omega)
    (by omega) (by omega)) ?_
  rintro k₃ m₃ ⟨c152, fr3, rfl⟩
  have same₃ : ∀ i, i < 2 ^ wordWidth 96 n → ((i < 155 ∧ i ≠ 152) ∨ (161 ≤ i ∧ i ≠ 169)) →
      m₃ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) :=
    fun i fi hi ↦ (fr3 i fi (by omega) (by omega)).trans (same₂ i fi (by omega))
  have c160₃ : Holds m₃ 160 s0 := by rw [Holds, fr3 160 (by omega) (by omega) (by omega)]; exact c160
  mstep copyWordCell_spec (v := BitVec.ofNat _ (q5RecBase n)) c152
  have st₄ : Static74 (cellUpdate m₃ 155 (.word (BitVec.ofNat _ (q5RecBase n)))) ctx L :=
    st.of_same (by omega)
      (fun i fi li ui ↦ by unfold low74Dir at li; cell_read [same₃ i fi (by omega)])
      (fun i fi li ui ↦ by cell_read [same₃ i fi (by omega)])
      (fun i fi li ui ↦ by cell_read [same₃ i fi (by omega)])
  have recs₄ := CacheRecordWords.of_same
    (m' := cellUpdate m₃ 155 (.word (BitVec.ofNat _ (q5RecBase n))))
    (fun i fi li ui ↦ by unfold q5RecBase at li; cell_read [same₃ i fi (by omega)])
    (by omega) records
  have proper' : ∀ r ∈ L.groupRecords74 g' row, recStart74 r < recStop74 r ∧ recStop74 r ≤ D :=
    proper
  refine MemSpec.mono (query74ProjectBuild_spec (s := s0) st₄ h12 (by rw [grp0]; exact nbr) Dpos
    proper' count (by unfold q5RecBase cstackBase; omega) (by unfold q5RecBase cstackBase; omega)
    (Or.inl le_rfl) (by omega) room2 recs₄ (by q5_read)
    (by rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega), same₃ 153 (by omega) (by omega)]; exact c153)
    (by rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega), same₃ 154 (by omega) (by omega)]; exact c154)
    (by q5_read)
    (by q5_read) (by rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      same₃ 161 (by omega) (by omega)]; exact iCell)
    (by rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      same₃ 162 (by omega) (by omega)]; exact jCell)) ?_
  rintro k₅ m₅ ⟨cache, fr5, same5, cost5⟩
  have keepAll : Keeps 170 (q5RecBase n) (segBase n 27) m m₅ := by
    intro i fi ci wi
    rcases wi with wi | wi
    · rw [fr5 i fi (by omega) (Or.inl wi) (Or.inl (by unfold q5RecBase at wi; omega))]
      cell_read [same₃ i fi (by omega)]
    · rw [fr5 i fi (by omega) (Or.inr (by unfold q5RecBase; omega)) (Or.inr wi)]
      cell_read [same₃ i fi (by omega)]
  refine ⟨s0, grp0, cache, keepAll, ?_, ?_, by omega⟩
  · intro i fi li ui
    rw [same5.read fi (by omega) (by omega)]
    cell_read [same₃ i fi (by omega)]
  · exact st.of_same (by omega) (keepAll.same (by unfold low74Dir; omega)
      (Or.inl (by unfold cstackBase q5RecBase; omega)))
      (keepAll.same (by omega) (Or.inl (by unfold q5RecBase; omega)))
      (keepAll.same (by omega) (Or.inl (by unfold q5RecBase; omega)))

@[expose] public def q5OffCase : Stmt :=
  .seq (subConstCell 140 150 1) (.seq q5Gather (.seq q5OffTail1 (.seq q5OffTail2
    (q5TargetLoop query74Target))))

public theorem q5OffCase_spec {C ε : ℝ} (rep : Q3Contract C ε) {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (npos : 1 ≤ n) {g g' : Fin L.G} {p : Fin L.count}
    (hp : ∀ v, L.grpOf v = g → L.pieceOf v = p) {o : ℕ} (ho : o < 25) (h12 : o ≠ 12)
    (nbr : L.groupNeighbour ctx.point g o = (g' : ℕ) + 1)
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    (Dpos : 0 < D) (Dle : D ≤ n)
    (rowsOk : ∀ v, L.pieceOf v = p → ∀ r ∈ row v, r.1 < r.2 ∧ r.2 ≤ D)
    (count : 2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n)
    (stored : ∀ v, L.grpOf v = g' → LocalRuns order ground (prev v) (row v))
    (big : ground.card ≤ D)
    (src : RowList74 m bS (L.pieceRows74 p row)) (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT)
    (list : RowListBuild74 m bT kT rows0)
    (room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length +
      (q5Interior L g (L.groupSize g)).length * D) ≤ regionBase n .query)
    (c150 : Holds m 150 ((g' : ℕ) + 1)) (c171 : Holds m 171 g) (c173 : Holds m 173 p)
    (c174 : Holds m 174 bS) (c175 : Holds m 175 D)
    (iCell : m (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ)))
    (jCell : m (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ)))
    (c163 : Holds m 163 bT) (c164 : Holds m 164 kT) (c165 : Holds m 165 rows0.length)
    (c168 : Holds m 168 (Nat.clog 2 (6 * n ^ 2 + 1))) :
    MemSpec q5OffCase m fun k m' ↦ ∃ blk : List (List (ℕ × ℕ)),
      List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground o s r ∧ r.length ≤ D)
        (q5Interior L g (L.groupSize g)) blk ∧
      RowListBuild74 m' bT kT (rows0 ++ blk) ∧ Holds m' 165 (rows0.length + blk.length) ∧
      Same 161 165 m m' ∧ Same 168 169 m m' ∧ Same 170 cstackBase m m' ∧
      Same (regionBase n .input) (regionBase n .sort) m m' ∧
      Same (regionBase n .views) (bT + rows0.length + 1) m m' ∧
      Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blk.map List.length).sum))
        (regionBase n .query) m m' ∧
      Same (segBase n 27) (2 ^ wordWidth 96 n) m m' ∧
      ∃ s0 : Fin n, L.grpOf s0 = g ∧
      (k : ℝ) ≤ q5RunCost C ε n blk + 163 * L.groupSize g + 117 * L.groupSize g' +
        (78 + 350 + 101) * (L.groupRecords74 g' row).length +
        229 * (2 * (L.groupRecords74 g' row).length + 3) * (3 * Nat.clog 2 (n + 2) + 1) +
        cacheBuild74Cost 300 (target74Start (L.groupRecords74 g' row) D)
          (target74Stop (L.groupRecords74 g' row) D)
          (target74Center ctx.point (L.groupRecords74 g' row) o) (target74Radius o)
          (target74Slab o (ctx.point s0)).1 (target74Slab o (ctx.point s0)).2
          (target74Len (L.groupRecords74 g' row) D)
          (List.finRange (L.groupRecords74 g' row).length) + 1095 := by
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
  mstep subConstCell_spec (a := (g' : ℕ) + 1) (k := 1) c150 (by omega) (by omega) (by omega)
    (by omega)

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
  refine MemSpec.bind (q5Gather_spec st₀ fitW hp' src₀ srcLow (by omega) count c140
    (by rw [Holds, s0r 173 (by omega) (by omega)]; exact c173)
    (by rw [Holds, s0r 174 (by omega) (by omega)]; exact c174)) ?_
  rintro k₁ m₁ ⟨recs₁, c143₁, keep₁, st₁, -, cost₁⟩
  have t1 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 159 ≤ i) (ui : i < q5RecBase n) (hi : i ≠ 140) :
      m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) :=
    (keep₁.read fi li (Or.inl ui)).trans (s0r i fi hi)
  have t1' (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 159 ≤ i)
      (ui : q5RecBase n + 4 * N ≤ i) : m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) :=
    (keep₁.read fi li (Or.inr ui)).trans (s0r i fi (by omega))
  have h1 (i v : ℕ) (h : Holds m i v) (li : 159 ≤ i) (ui : i < 256) : Holds m₁ i v := by
    rw [Holds, t1 i (by omega) li (by unfold q5RecBase; omega) (by omega)]; exact h
  refine MemSpec.bind (q5OffTail1_spec st₁ fitW (query74Dense_room Dle count).2 Dle domain count
    recs₁ c143₁ (h1 _ _ c175 (by omega) (by omega))) ?_
  rintro k₂ m₂ ⟨recs₂, cuts₂, c153₂, c154₂, c166₂, c167₂, sa₂, keep₂, sb₂, st₂, cost₂⟩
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
  refine MemSpec.bind (q5OffTail2_spec st₂ h12 nbr Dpos proper count recs₂ c153₂ c154₂
    (h2 _ _ c171 (by omega) (by omega) (by omega))
    (by rw [r2 161 (by omega) (by omega) (by omega)]; exact iCell)
    (by rw [r2 162 (by omega) (by omega) (by omega)]; exact jCell)) ?_
  rintro k₃ m₃ ⟨s0, grp0, cache₃, keep₃, same₃, st₃, cost₃⟩
  have h3 (i v : ℕ) (h : Holds m₂ i v) (li : 161 ≤ i) (ui : i < 256) (hi : i ≠ 169) :
      Holds m₃ i v := by
    rcases Nat.lt_or_ge i 169 with c | c
    · rw [Holds, same₃.read (by omega) li c]; exact h
    · rw [Holds, keep₃.read (by omega) (by omega) (Or.inl (by unfold q5RecBase; omega))]; exact h
  have hq0 : ∀ v, L.grpOf v = g → halfUnitCell (ctx.point v) = halfUnitCell (ctx.point s0) :=
    fun v hv ↦ ((st.valid.grp_spec v s0).mp (hv.trans grp0.symm)).2

  have listSame : Same bT (bT + kT + 1 + 3 * runsBefore rows0 rows0.length) m m₃ := by
    intro i fi li ui
    rw [keep₃.read fi (by omega) (Or.inl (by unfold q5RecBase; omega)),
      sb₂.read fi (by omega) (by omega), t1 i fi (by omega) (by unfold q5RecBase; omega) (by omega)]
  have cut₃ : ∀ i < (target74Cuts (L.groupRecords74 g' row) D).card,
      Holds m₃ (regionBase n .build + i)
        (rankCutValue (target74Cuts (L.groupRecords74 g' row) D) i) := fun i hi ↦ by
    rw [Holds, keep₃.read (by omega) (by omega) (Or.inl (by unfold q5RecBase; omega))]
    exact cuts₂ i hi
  refine MemSpec.mono (q5OffTargets_spec rep st₃ npos ho h12 nbr hq0 Dpos Dle proper count stored
    big cache₃ le_rfl (by omega) cut₃ (list.of_same (listSame.mono le_rfl le_rfl)) listLow room
    roomQ (h3 _ _ (h2 _ _ c171 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega))
    (by rw [same₃.read (by omega) (by omega) (by omega), r2 161 (by omega) (by omega) (by omega)]
        exact iCell)
    (by rw [same₃.read (by omega) (by omega) (by omega), r2 162 (by omega) (by omega) (by omega)]
        exact jCell)
    (h3 _ _ (h2 _ _ c163 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega))
    (h3 _ _ (h2 _ _ c164 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega))
    (h3 _ _ (h2 _ _ c165 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega))
    (h3 _ _ c166₂ (by omega) (by omega) (by omega)) (h3 _ _ c167₂ (by omega) (by omega) (by omega))
    (h3 _ _ (h2 _ _ c168 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega))) ?_
  rintro k₄ m₄ ⟨blk, fa, lst, c165₄, s1, s2, s3, sIn, sQ, sB, cost₄⟩

  have pre (i : ℕ) (fi : i < 2 ^ wordWidth 96 n)
      (hi : (161 ≤ i ∧ i < 166) ∨ (168 ≤ i ∧ i < regionBase n .sort ∧ i ≠ 169) ∨
        (regionBase n .views ≤ i ∧ i < regionBase n .build) ∨ segBase n 27 ≤ i) :
      m₃ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rcases hi with hi | hi | hi | hi
    · rw [same₃.read fi hi.1 (by omega), r2 i fi (by omega) hi.2]
    · rcases Nat.lt_or_ge i 169 with c | c
      · rw [same₃.read fi (by omega) c, t2 i fi hi.1 hi.2.1,
          t1 i fi (by omega) (by unfold q5RecBase; omega) (by omega)]
      · rw [keep₃.read fi (by omega) (Or.inl (by unfold q5RecBase; omega)), t2 i fi hi.1 hi.2.1,
          t1 i fi (by omega) (by unfold q5RecBase; omega) (by omega)]
    · rw [keep₃.read fi (by omega) (Or.inl (by unfold q5RecBase; omega)),
        sb₂.read fi (by omega) (by omega), t1 i fi (by omega) (by unfold q5RecBase; omega) (by omega)]
    · rw [keep₃.read fi (by omega) (Or.inr hi), keep₂.read fi (by omega) (Or.inr (by omega)),
        t1' i fi (by omega) (by omega)]
  refine ⟨blk, fa, lst, c165₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_, s0, grp0, ?_⟩
  · intro i fi li ui; rw [s1.read fi li ui]; exact pre i fi (Or.inl ⟨li, by omega⟩)
  · intro i fi li ui; rw [s2.read fi (by omega) ui]
    exact pre i fi (Or.inr (Or.inl ⟨li, by omega, by omega⟩))
  · intro i fi li ui
    rw [s3.read fi li ui]
    exact pre i fi (Or.inr (Or.inl ⟨by omega, by unfold cstackBase at ui; omega, by omega⟩))
  · intro i fi li ui
    rw [sIn.read fi li (by omega)]
    exact pre i fi (Or.inr (Or.inl ⟨by omega, ui, by omega⟩))
  · intro i fi li ui
    rw [sIn.read fi (by omega) ui]
    exact pre i fi (Or.inr (Or.inr (Or.inl ⟨li, by omega⟩)))
  · intro i fi li ui
    rw [sQ.read fi li ui]
    have := Nat.zero_le (blk.map List.length).sum
    exact pre i fi (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · intro i fi li ui
    rw [sB.read fi (by omega) ui]
    exact pre i fi (Or.inr (Or.inr (Or.inr li)))
  · have e1 : (k₁ : ℝ) ≤ 78 * N + 117 * L.groupSize g' + 181 := by exact_mod_cast cost₁
    have e2 : (k₂ : ℝ) ≤ 229 * (2 * N + 3) * (3 * Nat.clog 2 (n + 2) + 1) + 350 * N + 460 := by
      exact_mod_cast cost₂
    have e3 := (Nat.cast_le (α := ℝ)).mpr cost₃
    push_cast at e3 ⊢
    linarith

end tail

@[expose] public def q5CopyAct : Stmt :=
  .seq (copyWordCell 163 145) (.seq (copyWordCell 164 146) (.seq (copyWordCell 165 147)
  (.seq (storeConstCell 1 148) (.seq (query74SameCellCopy 128) (copyWordCell 147 165)))))

section copyTargets
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

@[expose] public def Q5CopyInv (m0 : Mem (wordWidth 96 n)) (L : StaticData74 n) (g : Fin L.G)
    (out : List (ℕ × ℕ)) (U bT kT : ℕ) (rows0 : List (List (ℕ × ℕ))) (t : ℕ)
    (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  RowListBuild74 m bT kT (rows0 ++ List.replicate (q5Interior L g t).length out) ∧
  Holds m 165 (rows0.length + (q5Interior L g t).length) ∧
  RunPairWords m U out ∧ Holds m 149 out.length ∧ Holds m 150 U ∧
  Same 161 165 m0 m ∧ Same 166 169 m0 m ∧ Same 170 cstackBase m0 m ∧
  Same (regionBase n .input) (bT + rows0.length + 1) m0 m ∧
  Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (q5Interior L g t).length * out.length))
    (2 ^ wordWidth 96 n) m0 m ∧
  a ≤ (50 * out.length + 131) * (q5Interior L g t).length + 163 * t

public theorem runsBefore_append_replicate_full (rows : List (List (ℕ × ℕ))) (out : List (ℕ × ℕ))
    (t : ℕ) : runsBefore (rows ++ List.replicate t out) (rows ++ List.replicate t out).length =
      runsBefore rows rows.length + t * out.length := by
  rw [runsBefore_append_full]
  simp [List.sum_replicate]

public theorem q5CopyTargets_spec {m0 : Mem (wordWidth 96 n)} (st : Static74 m0 ctx L)
    {g : Fin L.G} {out : List (ℕ × ℕ)} {U bT kT : ℕ} {rows0 : List (List (ℕ × ℕ))}
    (uLow : cstackBase ≤ U) (uBelow : U + 3 * out.length ≤ bT)
    (list : RowListBuild74 m0 bT kT rows0) (listLow : regionBase n .bfsWork ≤ bT)
    (room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length +
      (q5Interior L g (L.groupSize g)).length * out.length) ≤ regionBase n .query)
    (src : RunPairWords m0 U out) (gCell : Holds m0 171 g) (c149 : Holds m0 149 out.length)
    (c150 : Holds m0 150 U) (bCell : Holds m0 163 bT) (kCell : Holds m0 164 kT)
    (rCell : Holds m0 165 rows0.length) :
    MemSpec (q5TargetLoop q5CopyAct) m0 fun k m ↦
      RowListBuild74 m bT kT
        (rows0 ++ List.replicate (q5Interior L g (L.groupSize g)).length out) ∧
      Holds m 165 (rows0.length + (q5Interior L g (L.groupSize g)).length) ∧
      Same 161 165 m0 m ∧ Same 166 169 m0 m ∧ Same 170 cstackBase m0 m ∧
      Same (regionBase n .input) (bT + rows0.length + 1) m0 m ∧
      Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length +
        (q5Interior L g (L.groupSize g)).length * out.length)) (2 ^ wordWidth 96 n) m0 m ∧
      k ≤ (50 * out.length + 131) * (q5Interior L g (L.groupSize g)).length +
        163 * L.groupSize g + 49 := by
  obtain ⟨bI, bT', bS, bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have gsz := L.groupStart_add_groupSize_le g
  have uLow' : 256 ≤ U := uLow
  refine MemSpec.mono (q5TargetLoop_spec (ctx := ctx) (L := L) (g := g) (a0 := 0) fitW
    (Q5CopyInv m0 L g out U bT kT rows0) ?_ ?_ ?_ ?_ ?_) ?_
  · rintro t m a ⟨-, -, -, -, -, -, -, s3, sIn, -, -⟩
    refine ⟨q5_static_of_same st s3 sIn (by omega), ?_⟩
    exact gCell.of_same s3 (by omega) (by omega) (by unfold cstackBase; omega)
  · rintro t m m' a ⟨lst, c165, srcW, c149', c150', s1, s2, s3, sIn, sT, clk⟩ fr
    have sm : ∀ lo hi, (161 ≤ lo ∧ hi ≤ 169) ∨ 170 ≤ lo → Same lo hi m m' :=
      fun lo hi h i fi li ui ↦ fr i fi (by omega)
    refine ⟨lst.of_same (sm _ _ (Or.inr (by omega))), ?_,
      runPairWords_of_same srcW (sm _ _ (Or.inr (by omega))) (by omega), ?_, ?_,
      s1.trans (sm 161 165 (by omega)), s2.trans (sm 166 169 (by omega)),
      s3.trans (sm 170 cstackBase (by omega)), sIn.trans (sm _ _ (Or.inr (by omega))),
      sT.trans (sm _ _ (Or.inr (by omega))), clk⟩
    · rw [Holds, fr 165 (by omega) (by omega)]; exact c165
    · rw [Holds, fr 149 (by omega) (by omega)]; exact c149'
    · rw [Holds, fr 150 (by omega) (by omega)]; exact c150'
  · rintro t m a s ht pick ⟨lst, c165, srcW, c149', c150', s1, s2, s3, sIn, sT, clk⟩ c160 c169
    have intLt : (q5Interior L g t).length + 1 ≤ (q5Interior L g (L.groupSize g)).length := by
      have := q5Interior_length_mono L g (show t + 1 ≤ L.groupSize g by omega)
      rw [q5Interior_succ_some L g pick, List.length_append] at this
      simpa using this
    have mulLe : ((q5Interior L g t).length + 1) * out.length ≤
        (q5Interior L g (L.groupSize g)).length * out.length := Nat.mul_le_mul_right _ intLt
    rw [Nat.succ_mul] at mulLe
    have rbEq := runsBefore_append_replicate_full rows0 out (q5Interior L g t).length
    have b163 : Holds m 163 bT := bCell.of_same s1 (by omega) (by omega) (by omega)
    have k164 : Holds m 164 kT := kCell.of_same s1 (by omega) (by omega) (by omega)
    unfold q5CopyAct
    mstep copyWordCell_spec (v := BitVec.ofNat _ bT) b163
    mstep copyWordCell_spec (v := BitVec.ofNat _ kT) (by cell_read)
    mstep copyWordCell_spec (v := BitVec.ofNat _ (rows0.length + (q5Interior L g t).length))
      (by cell_read)
    mstep storeConstCell_spec (k := 1) (dst := 148)
    set rows := rows0 ++ List.replicate (q5Interior L g t).length out with hrows
    have rl : rows.length = rows0.length + (q5Interior L g t).length := by simp [hrows]
    have lst₁ := RowListBuild74.of_same lst (m' := cellUpdate (cellUpdate (cellUpdate (cellUpdate m
      145 (.word (BitVec.ofNat _ bT))) 146 (.word (BitVec.ofNat _ kT))) 147
      (.word (BitVec.ofNat _ (rows0.length + (q5Interior L g t).length)))) 148
      (.word (BitVec.ofNat _ 1))) (fun i fi li ui ↦ by cell_read)
    have src₁ := runPairWords_of_same srcW (m' := cellUpdate (cellUpdate (cellUpdate (cellUpdate m
      145 (.word (BitVec.ofNat _ bT))) 146 (.word (BitVec.ofNat _ kT))) 147
      (.word (BitVec.ofNat _ (rows0.length + (q5Interior L g t).length)))) 148
      (.word (BitVec.ofNat _ 1))) (fun i fi li ui ↦ by cell_read) (by omega)
    refine MemSpec.bind (query74SameCellCopy_spec (C := 128) (t := 1) (rows := rows) (by omega)
      (by omega) (by rw [rl]; omega) (by rw [hrows, rbEq]; omega) lst₁ src₁ (by q5_read)
      (by q5_read) (by rw [rl]; q5_read) (by q5_read) (by q5_read) (by q5_read)) ?_
    rintro c m₅ ⟨lst₅, src₅, c147, same0, same12, same20, keep5, cost5⟩
    refine MemSpec.mono (copyWordCell_spec (src := 147) (dst := 165)
      (v := BitVec.ofNat _ (rows.length + 1)) c147) ?_
    rintro c' m₆ ⟨rfl, rfl⟩
    have e5 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 152 ≤ i) (hi : i < bT + rows.length + 1) :
        m₅ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
      rw [keep5.read fi li (Or.inl hi)]
      cell_read
    have e5' (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 152 ≤ i)
        (hi : bT + kT + 1 + 3 * (runsBefore rows rows.length + 1 * out.length) ≤ i) :
        m₅ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
      rw [keep5.read fi li (Or.inr hi)]
      cell_read
    have e6 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 152 ≤ i) (hi : i < bT + rows.length + 1)
        (h165 : i ≠ 165) : cellUpdate m₅ 165 (.word (BitVec.ofNat _ (rows.length + 1)))
          (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
      rw [cellUpdate_other _ _ fi (by omega) h165]; exact e5 i fi li hi
    have lenS : (q5Interior L g (t + 1)).length = (q5Interior L g t).length + 1 := by
      rw [q5Interior_succ_some L g pick]; simp
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [lenS, List.replicate_succ', ← List.append_assoc]
      refine RowListBuild74.of_same (by simpa [hrows] using lst₅) fun i fi li ui ↦ ?_
      rw [cellUpdate_other _ _ fi (by omega) (by omega)]
    · rw [lenS, Holds, cellUpdate_same]
      simp [hrows, Nat.add_assoc]
    · exact runPairWords_of_same src₅ (fun i fi li ui ↦ by
        rw [cellUpdate_other _ _ fi (by omega) (by omega)]) (by omega)
    · rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega),
        same20.read (by omega) (by omega) (by omega)]; q5_read
    · rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega),
        same20.read (by omega) (by omega) (by omega)]; q5_read
    · intro i fi li ui
      rw [e6 i fi (by omega) (by omega) (by omega)]; exact s1.read fi li ui
    · intro i fi li ui
      rw [e6 i fi (by omega) (by omega) (by omega)]; exact s2.read fi li ui
    · intro i fi li ui
      rw [e6 i fi (by omega) (by unfold cstackBase at ui; omega) (by omega)]; exact s3.read fi li ui
    · intro i fi li ui
      rw [e6 i fi (by omega) (by omega) (by omega)]; exact sIn.read fi li (by omega)
    · intro i fi li ui
      rw [lenS, Nat.add_mul, one_mul] at li
      rw [cellUpdate_other _ _ fi (by omega) (by omega),
        e5' i fi (by omega) (by rw [hrows, rbEq]; omega)]
      exact sT.read fi (by omega) ui
    · rw [lenS, Nat.mul_succ]
      omega
    · rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega),
        e5 169 (by omega) (by omega) (by omega)]
      exact c169
  · rintro t m a ht pick ⟨lst, c165, srcW, c149', c150', s1, s2, s3, sIn, sT, clk⟩
    rw [Q5CopyInv, q5Interior_succ_none L g pick]
    exact ⟨lst, c165, srcW, c149', c150', s1, s2, s3, sIn, sT, by omega⟩
  · refine ⟨by simpa [q5Interior_zero] using list, by simpa [q5Interior_zero] using rCell, src,
      c149, c150, Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _,
      Same.refl _ _ _, by simp [q5Interior_zero]⟩
  · rintro k m ⟨a, ⟨lst, c165, -, -, -, s1, s2, s3, sIn, sT, clk⟩, hk⟩
    exact ⟨lst, c165, s1, s2, s3, sIn, sT, by omega⟩

end copyTargets

@[expose] public def q5SameCase : Stmt :=
  .seq (copyWordCell 171 140) (.seq q5Gather (.seq (q5RecBaseProg 144 152)
    (.seq (query74SameCellUnion 128) (q5TargetLoop q5CopyAct))))

@[expose] public def q5EmptyCase : Stmt :=
  .seq (storeConstCell 0 149) (.seq (copyWordCell 231 150) (q5TargetLoop q5CopyAct))

section sameEmpty
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5_forall₂_replicate {α β : Type*} {R : α → β → Prop} {x : β} :
    ∀ {ss : List α}, (∀ s ∈ ss, R s x) → List.Forall₂ R ss (List.replicate ss.length x)
  | [], _ => List.Forall₂.nil
  | s :: ss, h => by
    simp only [List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons (h s (by simp)) (q5_forall₂_replicate fun t ht ↦ h t (by simp [ht]))

public theorem q5Interior_mem {g : Fin L.G} {T : ℕ} {s : Fin n} (h : s ∈ q5Interior L g T) :
    ∃ t < T, q5Pick L g t = some s := by
  unfold q5Interior at h
  obtain ⟨t, ht, hp⟩ := List.mem_filterMap.mp h
  exact ⟨t, List.mem_range.mp ht, hp⟩

public theorem q5Interior_grp {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ)
    {g : Fin L.G} {s : Fin n} (h : s ∈ q5Interior L g (L.groupSize g)) :
    L.grpOf s = g ∧ s ∉ L.bd := by
  obtain ⟨t, ht, pick⟩ := q5Interior_mem h
  obtain ⟨hlt, hs, hbd⟩ := q5Pick_mem L pick
  refine ⟨?_, hbd⟩
  rw [hs]
  exact (hv.member_grpOf_eq_iff g _).mpr ⟨by simp, by simp; omega⟩

public theorem Static74.kind_offset_twelve {w : ℕ} {m : Mem w} (st : Static74 m ctx L)
    (s : Fin n) : offsetType74 (halfUnitCell (ctx.point s)) 12 = ctx.kind s + 1 := by
  rw [st.kind_eq]
  unfold offsetType74
  rw [gridOffsetCell_twelve]
  rfl

public theorem q5SameCase_spec {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L)
    {g : Fin L.G} {p : Fin L.count} (hp : ∀ v, L.grpOf v = g → L.pieceOf v = p)
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    (Dle : D ≤ n) (rowsOk : ∀ v, L.pieceOf v = p → ∀ r ∈ row v, r.1 < r.2 ∧ r.2 ≤ D)
    (count : 2 * (L.groupRecords74 g row).length ≤ n ^ 2 + 3 * n)
    (stored : ∀ v, L.grpOf v = g → LocalRuns order ground (prev v) (row v))
    (src : RowList74 m bS (L.pieceRows74 p row)) (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT)
    (list : RowListBuild74 m bT kT rows0)
    (room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length +
      (q5Interior L g (L.groupSize g)).length * D) ≤ regionBase n .query)
    (c171 : Holds m 171 g) (c173 : Holds m 173 p) (c174 : Holds m 174 bS)
    (c163 : Holds m 163 bT) (c164 : Holds m 164 kT) (c165 : Holds m 165 rows0.length) :
    MemSpec q5SameCase m fun k m' ↦ ∃ blk : List (List (ℕ × ℕ)),
      List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground 12 s r ∧ r.length ≤ D)
        (q5Interior L g (L.groupSize g)) blk ∧
      RowListBuild74 m' bT kT (rows0 ++ blk) ∧ Holds m' 165 (rows0.length + blk.length) ∧
      Same 161 165 m m' ∧ Same 168 169 m m' ∧ Same 170 cstackBase m m' ∧
      Same (regionBase n .input) (regionBase n .sort) m m' ∧
      Same (regionBase n .views) (bT + rows0.length + 1) m m' ∧
      Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blk.map List.length).sum))
        (regionBase n .query) m m' ∧
      Same (segBase n 27) (2 ^ wordWidth 96 n) m m' ∧
      k ≤ (blk.map fun r ↦ 50 * r.length + 131).sum + 163 * L.groupSize g +
        117 * L.groupSize g + 308 * (L.groupRecords74 g row).length +
        229 * ((L.groupRecords74 g row).length + 1) * (3 * Nat.clog 2 (n + 2) + 1) + 436 := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have h27 : segBase n 27 = 27 * seg n := rfl
  have hV : regionBase n .views = 8 * seg n := rfl
  have hSo : regionBase n .sort = 7 * seg n := rfl
  set N := (L.groupRecords74 g row).length with hN
  obtain ⟨room1, room2, room3, room4, room5, room6⟩ := q5RecBase_room n N count
  have listLow : regionBase n .bfsWork ≤ bT := by omega
  have listEnd := list.2.1
  have listTop : bT + kT + 1 + 3 * runsBefore rows0 rows0.length ≤ regionBase n .query := by
    have := Nat.zero_le ((q5Interior L g (L.groupSize g)).length * D); omega
  have proper : ∀ r ∈ L.groupRecords74 g row, recStart74 r < recStop74 r ∧ recStop74 r ≤ D :=
    fun r hr ↦ by
      obtain ⟨hg, hm⟩ := (st.valid.mem_groupRecords74 g row r).mp hr
      exact rowsOk r.2 (hp r.2 hg) r.1 hm
  obtain ⟨keyRoom, digits⟩ := query74SameCell_room Dle count
  unfold q5SameCase
  mstep copyWordCell_spec (v := BitVec.ofNat _ (g : ℕ)) c171
  have s0r (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (hi : i ≠ 140) :
      cellUpdate m 140 (.word (BitVec.ofNat _ (g : ℕ))) (BitVec.ofNat _ i) =
        m (BitVec.ofNat _ i) := cellUpdate_other _ _ fi (by omega) hi
  have st₀ : Static74 (cellUpdate m 140 (.word (BitVec.ofNat _ (g : ℕ)))) ctx L :=
    st.of_same (by omega) (fun i fi li ui ↦ s0r i fi (by unfold low74Dir at li; omega))
      (fun i fi li ui ↦ s0r i fi (by omega)) (fun i fi li ui ↦ s0r i fi (by omega))
  have src₀ := RowList74.of_same src (m' := cellUpdate m 140 (.word (BitVec.ofNat _ (g : ℕ))))
    (fun i fi li ui ↦ s0r i fi (by omega))
  refine MemSpec.bind (q5Gather_spec st₀ fitW hp src₀ srcLow (by omega) count
    (cellUpdate_same _ _ _)
    (by rw [Holds, s0r 173 (by omega) (by omega)]; exact c173)
    (by rw [Holds, s0r 174 (by omega) (by omega)]; exact c174)) ?_
  rintro k₁ m₁ ⟨recs₁, c143₁, keep₁, st₁, -, cost₁⟩
  have t1 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 159 ≤ i) (ui : i < q5RecBase n) :
      m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) :=
    (keep₁.read fi li (Or.inl ui)).trans (s0r i fi (by omega))
  have t1' (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 159 ≤ i)
      (ui : q5RecBase n + 4 * N ≤ i) : m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) :=
    (keep₁.read fi li (Or.inr ui)).trans (s0r i fi (by omega))
  refine MemSpec.bind (q5RecBaseProg_spec st₁.dirs.dir fitW (dst := 144) (scr := 152)
    (by omega) (by omega) (by omega)) ?_
  rintro k₂ m₂ ⟨c144, fr2, rfl⟩
  have recs₂ : CacheRecordWords m₂ recStart74 recStop74 (recCenter74 ctx.point) (q5RecBase n)
      (L.groupRecords74 g row) :=
    CacheRecordWords.of_same (fun i fi li ui ↦ fr2 i fi (by unfold q5RecBase at li; omega)
      (by unfold q5RecBase at li; omega)) (by omega) recs₁
  have dir₂ := st₁.dirs.dir
  obtain ⟨-, dc, -, -, db⟩ := dir₂
  refine MemSpec.bind (query74SameCellUnion_spec (C := 128) (S := regionBase n .sort)
    (ℓ := Nat.clog 2 (n + 2)) (D := D) rfl (by unfold low74Dir; omega)
    (by unfold cstackBase; omega) (by unfold q5RecBase; omega) (by omega) digits keyRoom
    (fun r hr ↦ (proper r hr).1) (fun r hr ↦ (proper r hr).2) recs₂
    (by rw [Holds, fr2 143 (by omega) (by omega) (by omega)]; exact c143₁) c144
    (show Holds _ 194 _ by rw [Holds, fr2 194 (by omega) (by omega) (by omega)]; exact dc)
    (show Holds _ 231 _ by rw [Holds, fr2 231 (by omega) (by omega) (by omega)]; exact db .sort))
    ?_
  rintro k₃ m₃ ⟨out, -, can, cover, outLe, words, c149, c150, -, -, keep₃, cost₃⟩
  have t3 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 160 ≤ i) (ui : i < regionBase n .sort) :
      m₃ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [keep₃.read fi li (Or.inl ui), fr2 i fi (by omega) (by omega),
      t1 i fi (by omega) (by unfold q5RecBase; omega)]
  have t3' (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : regionBase n .sort + 12 * N + 6 ≤ i)
      (ui : i < regionBase n .build) : m₃ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [keep₃.read fi (by omega) (Or.inr li), fr2 i fi (by omega) (by omega),
      t1 i fi (by omega) (by unfold q5RecBase; omega)]
  have t3'' (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : segBase n 27 ≤ i) :
      m₃ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [keep₃.read fi (by omega) (Or.inr (by omega)), fr2 i fi (by omega) (by omega),
      t1' i fi (by omega) (by unfold q5RecBase; omega)]
  have h3 (i v : ℕ) (h : Holds m i v) (li : 160 ≤ i) (ui : i < 256) : Holds m₃ i v := by
    rw [Holds, t3 i (by omega) li (by omega)]; exact h
  have st₃ : Static74 m₃ ctx L := st.of_same (by omega)
    (fun i fi li ui ↦ t3 i fi (by unfold low74Dir at li; omega) (by unfold cstackBase at ui; omega))
    (fun i fi li ui ↦ t3 i fi (by omega) (by omega)) (fun i fi li ui ↦ t3 i fi (by omega) (by omega))
  have list₃ : RowListBuild74 m₃ bT kT rows0 :=
    list.of_same fun i fi li ui ↦ t3' i fi (by omega) (by omega)

  have stopLe : ∀ r ∈ out, r.2 ≤ D := by
    intro r hr
    have pos := can.1 r hr
    have mem : r.2 - 1 ∈ runSet out := ⟨r, hr, by omega, by omega⟩
    rw [cover, recRuns74_records] at mem
    obtain ⟨q, hq, -, hq2⟩ := mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    have := (proper x hx).2
    unfold recStop74 at this
    omega
  have outD : out.length ≤ D := by
    have := canonicalRuns_length_le can stopLe; omega
  have mulLe : (q5Interior L g (L.groupSize g)).length * out.length ≤
      (q5Interior L g (L.groupSize g)).length * D := Nat.mul_le_mul_left _ outD
  refine MemSpec.mono (q5CopyTargets_spec st₃ (by unfold cstackBase; omega)
    (by omega) list₃ listLow room (by omega) words (h3 _ _ c171 (by omega) (by omega)) c149 c150
    (h3 _ _ c163 (by omega) (by omega)) (h3 _ _ c164 (by omega) (by omega))
    (h3 _ _ c165 (by omega) (by omega))) ?_
  rintro k₄ m₄ ⟨lst, c165₄, s1, s2, s3, sIn, sT, cost₄⟩
  have typed : ∀ s ∈ q5Interior L g (L.groupSize g),
      Q5Row ctx prev order ground 12 s out ∧ out.length ≤ D := by
    intro s hs
    obtain ⟨grp, hbd⟩ := q5Interior_grp st.valid hs
    refine ⟨?_, outD⟩
    unfold Q5Row LocalRuns
    rw [st.kind_offset_twelve s, st.pieceTyped_sameCell_records hbd
      (fun v hv ↦ stored v (hv.trans grp)), grp, cover, recRuns74_records]
  refine ⟨List.replicate (q5Interior L g (L.groupSize g)).length out,
    q5_forall₂_replicate typed, lst, by simpa using c165₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i fi li ui; rw [s1.read fi li ui]; exact t3 i fi (by omega) (by omega)
  · intro i fi li ui; rw [s2.read fi (by omega) ui]; exact t3 i fi (by omega) (by omega)
  · intro i fi li ui; rw [s3.read fi li ui]
    exact t3 i fi (by omega) (by unfold cstackBase at ui; omega)
  · intro i fi li ui; rw [sIn.read fi li (by omega)]; exact t3 i fi (by omega) ui
  · intro i fi li ui; rw [sIn.read fi (by omega) ui]; exact t3' i fi (by omega) (by omega)
  · intro i fi li ui
    simp only [List.map_replicate, List.sum_replicate, smul_eq_mul] at li
    rw [sT.read fi (by omega) (by omega)]
    exact t3' i fi (by omega) (by omega)
  · intro i fi li ui
    rw [sT.read fi (by omega) ui]
    exact t3'' i fi li
  · have := Nat.mul_comm (q5Interior L g (L.groupSize g)).length (50 * out.length + 131)
    simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
    try rw [← hN] at cost₁ cost₃
    generalize 229 * (N + 1) * (3 * Nat.clog 2 (n + 2) + 1) = X at *
    omega

public theorem q5EmptyCase_spec {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L)
    {g : Fin L.G} {o : ℕ} (ho : o < 25) (nbr0 : L.groupNeighbour ctx.point g o = 0)
    {D bT kT : ℕ} {prev : Fin n → Set (Fin n)} {order : Fin n ≃ Fin n}
    {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    (list : RowListBuild74 m bT kT rows0) (listLow : regionBase n .views ≤ bT)
    (room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * runsBefore rows0 rows0.length ≤ regionBase n .query)
    (c171 : Holds m 171 g) (c163 : Holds m 163 bT) (c164 : Holds m 164 kT)
    (c165 : Holds m 165 rows0.length) :
    MemSpec q5EmptyCase m fun k m' ↦ ∃ blk : List (List (ℕ × ℕ)),
      List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground o s r ∧ r.length ≤ D)
        (q5Interior L g (L.groupSize g)) blk ∧
      RowListBuild74 m' bT kT (rows0 ++ blk) ∧ Holds m' 165 (rows0.length + blk.length) ∧
      Same 161 165 m m' ∧ Same 168 169 m m' ∧ Same 170 cstackBase m m' ∧
      Same (regionBase n .input) (regionBase n .sort) m m' ∧
      Same (regionBase n .views) (bT + rows0.length + 1) m m' ∧
      Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blk.map List.length).sum))
        (regionBase n .query) m m' ∧
      Same (segBase n 27) (2 ^ wordWidth 96 n) m m' ∧
      k ≤ (blk.map fun r ↦ 50 * r.length + 131).sum + 163 * L.groupSize g + 56 := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have h27 : segBase n 27 = 27 * seg n := rfl
  have hV : regionBase n .views = 8 * seg n := rfl
  have hSo : regionBase n .sort = 7 * seg n := rfl
  have listEnd := list.2.1
  obtain ⟨-, -, -, -, db⟩ := st.dirs.dir
  have d231 : Holds m 231 (regionBase n .sort) := db .sort
  unfold q5EmptyCase
  mstep storeConstCell_spec (k := 0) (dst := 149)
  mstep copyWordCell_spec (v := BitVec.ofNat _ (regionBase n .sort)) (by cell_read)
  have t0 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (h1 : i ≠ 149) (h2 : i ≠ 150) :
      cellUpdate (cellUpdate m 149 (.word (BitVec.ofNat _ 0))) 150
        (.word (BitVec.ofNat _ (regionBase n .sort))) (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [cellUpdate_other _ _ fi (by omega) h2, cellUpdate_other _ _ fi (by omega) h1]
  have st₀ : Static74 (cellUpdate (cellUpdate m 149 (.word (BitVec.ofNat _ 0))) 150
      (.word (BitVec.ofNat _ (regionBase n .sort)))) ctx L :=
    st.of_same (by omega) (fun i fi li ui ↦ t0 i fi (by unfold low74Dir at li; omega)
      (by unfold low74Dir at li; omega))
      (fun i fi li ui ↦ t0 i fi (by omega) (by omega)) (fun i fi li ui ↦ t0 i fi (by omega) (by omega))
  have h0 (i v : ℕ) (h : Holds m i v) (li : 151 ≤ i) (ui : i < 256) :
      Holds (cellUpdate (cellUpdate m 149 (.word (BitVec.ofNat _ 0))) 150
        (.word (BitVec.ofNat _ (regionBase n .sort)))) i v := by
    rw [Holds, t0 i (by omega) (by omega) (by omega)]; exact h
  refine MemSpec.mono (q5CopyTargets_spec (out := []) (U := regionBase n .sort) st₀
    (by unfold cstackBase; omega)
    (by simp; omega) (list.of_same fun i fi li ui ↦ t0 i fi (by omega) (by omega))
    (by omega) room (by simpa using roomQ) trivial (h0 _ _ c171 (by omega) (by omega))
    (by q5_read) (by q5_read) (h0 _ _ c163 (by omega) (by omega)) (h0 _ _ c164 (by omega) (by omega))
    (h0 _ _ c165 (by omega) (by omega))) ?_
  rintro k m' ⟨lst, c165', s1, s2, s3, sIn, sT, cost⟩
  have typed : ∀ s ∈ q5Interior L g (L.groupSize g),
      Q5Row ctx prev order ground o s [] ∧ ([] : List (ℕ × ℕ)).length ≤ D := by
    intro s hs
    obtain ⟨grp, hbd⟩ := q5Interior_grp st.valid hs
    refine ⟨?_, by simp⟩
    unfold Q5Row LocalRuns
    rw [st.pieceTyped_offset_zero prev hbd ho (by rw [grp]; exact nbr0), runSet_nil]
    simp
  refine ⟨List.replicate (q5Interior L g (L.groupSize g)).length [],
    q5_forall₂_replicate typed, lst, by simpa using c165', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i fi li ui; rw [s1.read fi li ui]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui; rw [s2.read fi (by omega) ui]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui; rw [s3.read fi li ui]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui; rw [sIn.read fi li (by omega)]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui; rw [sIn.read fi (by omega) ui]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui
    simp only [List.map_replicate, List.sum_replicate, smul_eq_mul, List.length_nil,
      Nat.mul_zero, Nat.add_zero] at li
    rw [sT.read fi (by simp; omega) (by omega)]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui
    rw [sT.read fi (by simp; omega) ui]; exact t0 i fi (by omega) (by omega)
  · simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at cost
    simp only [List.map_replicate, List.sum_replicate, smul_eq_mul, List.length_nil, Nat.mul_zero,
      Nat.zero_add]
    omega

end sameEmpty

@[expose] public def q5RealEq (dst a b : ℕ) : Stmt :=
  .seq (loadRealReg 0 a) (.seq (loadRealReg 1 b) (.seq (.prim (.realBinary .eq 2 0 1))
    (storeRankArcControl 2 7 dst)))

public theorem q5RealEq_spec {w dst a b : ℕ} {x y : ℝ} {m : Mem w}
    (aCell : m (BitVec.ofNat w a) = some (.real x)) (bCell : m (BitVec.ofNat w b) = some (.real y))
    (aFits : a < 2 ^ w := by omega) (bFits : b < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (q5RealEq dst a b) m (Writes 7 (cellUpdate m dst (comparisonWord w (decide (x = y))))) := by
  refine MemSpec.of_exec fun tape cursor σ hσ ↦ ?_
  subst hσ
  obtain ⟨s1, e1, r10, m1, -⟩ := loadRealReg_exec (σ := σ) (slot := a) (tape := tape)
    (cursor := cursor) 0 aFits aCell
  obtain ⟨s2, e2, r21, m2, o2⟩ := loadRealReg_exec (σ := s1) (slot := b) (tape := tape)
    (cursor := cursor) 1 bFits (by rw [m1]; exact bCell)
  have r20 : s2.reg 0 = some (.real x) := by rw [o2 0 (by decide) (by decide)]; exact r10
  have e3 := Exec.realBinaryValue (tape := tape) (cursor := cursor) .eq 2 0 1 r20 r21
    (value := comparisonWord w (decide (x = y))) rfl
  obtain ⟨s4, e4, m4, -⟩ := storeRankArcControl_exec
    (σ := s2.writeRegisterValue 2 (comparisonWord w (decide (x = y))))
    (value := if decide (x = y) then 1 else 0) (tape := tape) (cursor := cursor) 2 7 (by decide)
    dstFits (by simp [Store.writeRegisterValue, comparisonWord])
  refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
  rw [m4]
  funext i
  simp [cellUpdate, Store.writeRegisterValue, m2, m1, comparisonWord]

@[expose] public def q5AdvanceIJ : Stmt :=
  .seq (proj74RealConst 155 1) (.seq (proj74RealOp .add 162 162 155) (.seq (proj74RealConst 155 3)
  (.seq (q5RealEq 156 162 155) (.seq (proj74RealConst 155 1)
  (iteCell 156 q5Skip (.seq (proj74RealConst 162 (-2)) (proj74RealOp .add 161 161 155)))))))

public theorem q5_offset_succ (o : ℕ) :
    (o % 5 = 4 → offsetJ74 o + 1 = 3 ∧ offsetJ74 (o + 1) = -2 ∧
      offsetI74 (o + 1) = offsetI74 o + 1) ∧
    (o % 5 ≠ 4 → offsetJ74 o + 1 ≠ 3 ∧ offsetJ74 (o + 1) = offsetJ74 o + 1 ∧
      offsetI74 (o + 1) = offsetI74 o) := by
  unfold offsetI74 offsetJ74
  refine ⟨fun h ↦ ⟨by omega, by omega, by omega⟩, fun h ↦ ⟨by omega, by omega, by omega⟩⟩

public theorem q5AdvanceIJ_spec {w o : ℕ} {m : Mem w} (fits : 256 < 2 ^ w)
    (iCell : m (BitVec.ofNat w 161) = some (.real ((offsetI74 o : ℤ) : ℝ)))
    (jCell : m (BitVec.ofNat w 162) = some (.real ((offsetJ74 o : ℤ) : ℝ))) :
    MemSpec q5AdvanceIJ m fun k m' ↦
      m' (BitVec.ofNat w 161) = some (.real ((offsetI74 (o + 1) : ℤ) : ℝ)) ∧
      m' (BitVec.ofNat w 162) = some (.real ((offsetJ74 (o + 1) : ℤ) : ℝ)) ∧
      (∀ i, i < 2 ^ w → i ≠ 155 → i ≠ 156 → i ≠ 161 → i ≠ 162 →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ k ≤ 37 := by
  obtain ⟨four, notFour⟩ := q5_offset_succ o
  unfold q5AdvanceIJ
  mstep proj74RealConst_spec (dst := 155) (q := 1)
  mstep proj74RealOp_spec (op := .add) (x := ((offsetJ74 o : ℤ) : ℝ)) (y := ((1 : ℚ) : ℝ))
    (z := ((offsetJ74 o : ℤ) : ℝ) + ((1 : ℚ) : ℝ)) (by cell_read) (by cell_read) rfl
  mstep proj74RealConst_spec (dst := 155) (q := 3)
  mstep q5RealEq_spec (x := ((offsetJ74 o : ℤ) : ℝ) + ((1 : ℚ) : ℝ)) (y := ((3 : ℚ) : ℝ))
    (dst := 156) (by cell_read) (by cell_read)
  mstep proj74RealConst_spec (dst := 155) (q := 1)
  by_cases h4 : o % 5 = 4
  · obtain ⟨e1, e2, e3⟩ := four h4
    have hz : offsetJ74 o = 2 := by omega
    have hJ : ((offsetJ74 o : ℤ) : ℝ) + ((1 : ℚ) : ℝ) = ((3 : ℚ) : ℝ) := by rw [hz]; norm_num
    refine MemSpec.iteCell_nonzero (v := 1) ?_ (one_ne_zero_word (by omega)) ?_
    · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega), cellUpdate_same]
      simp [comparisonWord]
      intro hc; exfalso; apply hc; rw [hz]; norm_num
    mstep proj74RealConst_spec (dst := 162) (q := -2)
    mlast proj74RealOp_spec (op := .add) (dst := 161) (a := 161) (b := 155)
      (x := ((offsetI74 o : ℤ) : ℝ)) (y := ((1 : ℚ) : ℝ))
      (z := ((offsetI74 o : ℤ) : ℝ) + ((1 : ℚ) : ℝ)) (by cell_read) (by cell_read) rfl
    refine ⟨by rw [e3]; push_cast; cell_read, by rw [e2]; push_cast; cell_read,
      fun i fi a b c d ↦ by cell_read, by omega⟩
  · obtain ⟨e1, e2, e3⟩ := notFour h4
    have ne : ¬ (((offsetJ74 o : ℤ) : ℝ) + ((1 : ℚ) : ℝ) = ((3 : ℚ) : ℝ)) := by
      intro h
      have h2 : ((offsetJ74 o : ℤ) : ℝ) = 2 := by norm_num at h; linarith
      have h3 : offsetJ74 o = 2 := by exact_mod_cast h2
      omega
    refine MemSpec.iteCell_zero ?_ ?_
    · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega), cellUpdate_same]
      simp [comparisonWord]
      intro hc; exfalso
      have h2 : ((offsetJ74 o : ℤ) : ℝ) = 2 := by linarith
      have h3 : offsetJ74 o = 2 := by exact_mod_cast h2
      unfold offsetJ74 at h3; omega
    refine MemSpec.mono (q5Skip_spec (by omega)) ?_
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨by rw [e3]; cell_read, by rw [e2]; push_cast; cell_read,
      fun i fi a b c d ↦ by cell_read, by omega⟩

@[expose] public def q5DispatchPre : Stmt :=
  .seq (storeConstCell 25 152) (.seq (subCells 152 152 170)
  (.seq (storeConstCell 12 153) (.seq (order74OpCells .eq 154 152 153)
  (.seq (addConstCell 158 193 1) (.seq (addConstCell 153 152 19) (.seq (mulCells 153 153 158)
  (.seq (bumpCell 153 227 153 1) (.seq (bumpCell 153 153 171 1)
    (derefWordCell 153 16 150)))))))))

section dispatch
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5DispatchPre_spec {w : ℕ} {m : Mem w} (st : Static74 m ctx L)
    (fitW : 256 * seg n ≤ 2 ^ w) {g : Fin L.G} {o : ℕ} (ho : o < 25)
    (c170 : Holds m 170 (25 - o)) (c171 : Holds m 171 g) :
    MemSpec q5DispatchPre m fun k m' ↦
      m' (BitVec.ofNat w 154) = some (comparisonWord w
        (BitVec.ofNat w o == BitVec.ofNat w 12)) ∧
      Holds m' 150 (L.groupNeighbour ctx.point g o) ∧
      Keeps 160 0 0 m m' ∧ Same 0 150 m m' ∧ k = 62 := by
  obtain ⟨-, -, bS, -, -⟩ := static74_bases n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  obtain ⟨-, -, gN⟩ := st.sizes
  have gLt : (g : ℕ) < n := g.isLt.trans_le gN
  obtain ⟨d193, d227, -, -, -, -⟩ := q5_static_reads st g
  have nsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  have big : 3 * seg n + 44 * (n + 1) + n + 16 < 4 * seg n := by nlinarith
  have rnb : Holds m (3 * seg n + (o + 19) * (n + 1) + g + 16)
      (L.groupNeighbour ctx.point g o) := by
    have := st.grpNbr g ⟨o, ho⟩
    rwa [bS, show 3 * seg n + stVec n (19 + o) + (g : ℕ) = 3 * seg n + (o + 19) * (n + 1) + g + 16
      by unfold stVec; ring] at this
  have mulLe : (o + 19) * (n + 1) ≤ 44 * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  unfold q5DispatchPre
  mstep storeConstCell_spec (k := 25) (dst := 152)
  mstep subCells_spec (a := 25) (b := 25 - o) (by cell_read) (by cell_read)
  have e : 25 - (25 - o) = o := by omega
  mstep storeConstCell_spec (k := 12) (dst := 153)
  mstep order74OpCells_spec (op := .eq) (x := BitVec.ofNat w o)
    (y := BitVec.ofNat w 12) (dst := 154) (by cell_read [e]) (by cell_read) rfl
  mstep addConstCell_spec (a := n) (by cell_read)
  mstep addConstCell_spec (a := o) (by cell_read [e])
  mstep mulCells_spec (a := o + 19) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := 3 * seg n) (b := (o + 19) * (n + 1))
    (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := 3 * seg n + 1 * ((o + 19) * (n + 1)))
    (b := g) (by cell_read) (by cell_read)
  mlast derefWordCell_spec (off := 16)
    (p := 3 * seg n + 1 * ((o + 19) * (n + 1)) + 1 * g) (by cell_read)
    (by rw [one_mul, one_mul]; cell_read)
  refine ⟨by cell_read, by q5_read, ?_, ?_, rfl⟩
  · q5_keeps
  · q5_same

end dispatch

@[expose] public def CacheLinear (C1 ε : ℝ) : Prop :=
  ∀ (M n : ℕ), 1 ≤ n → M ≤ 3 * n ^ 2 →
    ∀ (start stop : Fin M → ℕ) (center : Fin M → ℝ × ℝ) (R left right : ℝ), left < right →
    (∀ i, start i < stop i) →
    (∀ i, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center i).1) ^ 2) →
    ∀ len : ℕ, 0 < len → len ≤ 2 * M + 1 →
      (cacheBuild74Cost 300 start stop center R left right len (List.finRange M) : ℝ) ≤
        C1 * (n : ℝ) ^ ε * ((M : ℝ) + 1)

@[expose] public noncomputable def q5RecTerm (C1 ε : ℝ) (n N gs : ℕ) : ℝ :=
  C1 * (n : ℝ) ^ ε * ((N : ℝ) + 1) +
    229 * (2 * (N : ℝ) + 3) * (3 * (Nat.clog 2 (n + 2) : ℝ) + 1) + 529 * N + 117 * gs + 1095

@[expose] public noncomputable def q5SrcCost {n : ℕ} (C1 ε : ℝ) (L : StaticData74 n)
    (point : Fin n → ℝ × ℝ) (row : Fin n → List (ℕ × ℕ)) (g : Fin L.G) (o : ℕ) : ℝ :=
  if o = 12 then q5RecTerm C1 ε n (L.groupRecords74 g row).length (L.groupSize g)
  else if h : L.groupNeighbour point g o = 0 then 56
  else q5RecTerm C1 ε n
    (L.groupRecords74 ⟨L.groupNeighbour point g o - 1, by
      have := StaticData74.groupNeighbour_le (L := L) point g o; omega⟩ row).length
    (L.groupSize ⟨L.groupNeighbour point g o - 1, by
      have := StaticData74.groupNeighbour_le (L := L) point g o; omega⟩)

public theorem q5RunCost_ge {C ε : ℝ} (Cpos : 0 ≤ C) (n : ℕ) :
    ∀ blk : List (List (ℕ × ℕ)),
      (((blk.map fun r ↦ 50 * r.length + 131).sum : ℕ) : ℝ) ≤ q5RunCost C ε n blk
  | [] => by simp [q5RunCost]
  | r :: rs => by
    have ih := q5RunCost_ge (ε := ε) Cpos n rs
    have hp : 0 ≤ C * (n : ℝ) ^ ε * ((r.length : ℝ) + 1) := by positivity
    simp only [q5RunCost, List.map_cons, List.sum_cons] at ih ⊢
    push_cast at ih ⊢
    linarith

@[expose] public def q5OffsetBody : Stmt :=
  .seq q5DispatchPre (.seq (iteCell 154 (iteCell 150 q5EmptyCase q5OffCase) q5SameCase)
    (.seq q5AdvanceIJ (subConstCell 170 170 1)))

section step
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

@[expose] public def Q5StepPost (C ε B : ℝ) (m m' : Mem (wordWidth 96 n))
    (ctx : Section74Context n) (L : StaticData74 n) (g : Fin L.G) (o D bT kT : ℕ)
    (prev : Fin n → Set (Fin n)) (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (rows0 : List (List (ℕ × ℕ))) (k : ℕ) : Prop :=
  ∃ blk : List (List (ℕ × ℕ)),
    List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground o s r ∧ r.length ≤ D)
      (q5Interior L g (L.groupSize g)) blk ∧
    RowListBuild74 m' bT kT (rows0 ++ blk) ∧ Holds m' 165 (rows0.length + blk.length) ∧
    Same 161 165 m m' ∧ Same 168 169 m m' ∧ Same 170 cstackBase m m' ∧
    Same (regionBase n .input) (regionBase n .sort) m m' ∧
    Same (regionBase n .views) (bT + rows0.length + 1) m m' ∧
    Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blk.map List.length).sum))
      (regionBase n .query) m m' ∧
    Same (segBase n 27) (2 ^ wordWidth 96 n) m m' ∧
    (k : ℝ) ≤ q5RunCost C ε n blk + 163 * L.groupSize g + B

public theorem q5Cases_spec {C C1 ε : ℝ} (rep : Q3Contract C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (npos : 1 ≤ n) {g : Fin L.G} {p : Fin L.count}
    (hp : ∀ v, L.grpOf v = g → L.pieceOf v = p) {o : ℕ} (ho : o < 25)
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    (Dpos : 0 < D) (Dle : D ≤ n)
    (rowsOk : ∀ v, L.pieceOf v = p → ∀ r ∈ row v, r.1 < r.2 ∧ r.2 ≤ D)
    (count : ∀ g' : Fin L.G, (∀ v, L.grpOf v = g' → L.pieceOf v = p) →
      2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n)
    (stored : ∀ v, L.pieceOf v = p → LocalRuns order ground (prev v) (row v))
    (big : ground.card ≤ D)
    (src : RowList74 m bS (L.pieceRows74 p row)) (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT)
    (list : RowListBuild74 m bT kT rows0)
    (room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length +
      (q5Interior L g (L.groupSize g)).length * D) ≤ regionBase n .query)
    (c154 : m (BitVec.ofNat (wordWidth 96 n) 154) = some (comparisonWord (wordWidth 96 n)
        (BitVec.ofNat (wordWidth 96 n) o == BitVec.ofNat (wordWidth 96 n) 12)))
    (c150 : Holds m 150 (L.groupNeighbour ctx.point g o))
    (c171 : Holds m 171 g) (c173 : Holds m 173 p) (c174 : Holds m 174 bS) (c175 : Holds m 175 D)
    (iCell : m (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ)))
    (jCell : m (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ)))
    (c163 : Holds m 163 bT) (c164 : Holds m 164 kT) (c165 : Holds m 165 rows0.length)
    (c168 : Holds m 168 (Nat.clog 2 (6 * n ^ 2 + 1))) :
    MemSpec (iteCell 154 (iteCell 150 q5EmptyCase q5OffCase) q5SameCase) m fun k m' ↦
      Q5StepPost C ε (q5SrcCost C1 ε L ctx.point row g o + 8) m m' ctx L g o D bT kT prev order
        ground rows0 k := by
  have fitW := segments_fit n
  have low := low_le_seg n
  have hV : regionBase n .views = 8 * seg n := rfl
  have nR : (0 : ℝ) ≤ (n : ℝ) ^ ε := by positivity
  have gzle : L.groupSize g ≤ n := by have := L.groupStart_add_groupSize_le g; omega
  have roomQ0 : bT + kT + 1 + 3 * runsBefore rows0 rows0.length ≤ regionBase n .query := by
    have := Nat.zero_le ((q5Interior L g (L.groupSize g)).length * D); omega
  have intLe := q5RunCost_ge (ε := ε) Cpos n
  have lg : (0 : ℝ) ≤ 3 * (Nat.clog 2 (n + 2) : ℝ) + 1 := by positivity
  by_cases h12 : o = 12
  ·
    subst h12
    have hw : (BitVec.ofNat (wordWidth 96 n) 12 == BitVec.ofNat (wordWidth 96 n) 12) = true := by
      simp
    rw [hw] at c154
    refine MemSpec.iteCell_nonzero (v := 1) (by simpa [comparisonWord] using c154)
      (one_ne_zero_word (by omega)) (MemSpec.mono (q5SameCase_spec st hp Dle rowsOk (count g hp)
        (fun v hv ↦ stored v (hp v hv)) src srcLow srcBelow list room roomQ c171 c173 c174 c163
        c164 c165) ?_)
    rintro k m' ⟨blk, fa, lst, c165', s1, s2, s3, sIn, sV, sQ, sB, cost⟩
    refine ⟨blk, fa, lst, c165', s1, s2, s3, sIn, sV, sQ, sB, ?_⟩
    have e1 := intLe blk
    have hc : ((k + 3 : ℕ) : ℝ) ≤ (((blk.map fun r ↦ 50 * r.length + 131).sum : ℕ) : ℝ) +
        163 * L.groupSize g + 117 * L.groupSize g + 308 * (L.groupRecords74 g row).length +
        229 * ((L.groupRecords74 g row).length + 1) * (3 * Nat.clog 2 (n + 2) + 1) + 439 := by
      exact_mod_cast (by omega : k + 3 ≤ _)
    have r3 : 229 * (((L.groupRecords74 g row).length : ℝ) + 1) *
        (3 * (Nat.clog 2 (n + 2) : ℝ) + 1) ≤
        229 * (2 * ((L.groupRecords74 g row).length : ℝ) + 3) *
          (3 * (Nat.clog 2 (n + 2) : ℝ) + 1) := by nlinarith
    have c1 : 0 ≤ C1 * (n : ℝ) ^ ε * (((L.groupRecords74 g row).length : ℝ) + 1) := by positivity
    unfold q5SrcCost
    rw [if_pos rfl]
    unfold q5RecTerm
    push_cast at hc e1 ⊢
    linarith
  · have hw : (BitVec.ofNat (wordWidth 96 n) o == BitVec.ofNat (wordWidth 96 n) 12) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact h12 this
    rw [hw] at c154
    refine MemSpec.iteCell_zero (by simpa [comparisonWord] using c154) ?_
    by_cases h0 : L.groupNeighbour ctx.point g o = 0
    ·
      rw [h0] at c150
      refine MemSpec.iteCell_zero (by simpa using c150) (MemSpec.mono (q5EmptyCase_spec
        (prev := prev) (order := order) (ground := ground) (D := D) st ho h0 list
        (by omega) room roomQ0 c171 c163 c164 c165) ?_)
      rintro k m' ⟨blk, fa, lst, c165', s1, s2, s3, sIn, sV, sQ, sB, cost⟩
      refine ⟨blk, fa, lst, c165', s1, s2, s3, sIn, sV, sQ, sB, ?_⟩
      have e1 := intLe blk
      have hc : ((k + 4 + 4 : ℕ) : ℝ) ≤ (((blk.map fun r ↦ 50 * r.length + 131).sum : ℕ) : ℝ) +
          163 * L.groupSize g + 64 := by
        exact_mod_cast (by omega : k + 4 + 4 ≤ _)
      unfold q5SrcCost
      rw [if_neg h12, dif_pos h0]
      push_cast at hc e1 ⊢
      linarith
    ·
      have hle := StaticData74.groupNeighbour_le (L := L) ctx.point g o
      obtain ⟨-, -, gN⟩ := st.sizes
      set g' : Fin L.G := ⟨L.groupNeighbour ctx.point g o - 1, by omega⟩ with hg'
      have nbr : L.groupNeighbour ctx.point g o = (g' : ℕ) + 1 := by simp [hg']; omega
      have nz : BitVec.ofNat (wordWidth 96 n) (L.groupNeighbour ctx.point g o) ≠ 0 :=
        ofNat_word_ne_zero (by omega) (by omega)
      obtain ⟨u, hu⟩ := st.valid.grp_surj g
      have hp' : ∀ v, L.grpOf v = g' → L.pieceOf v = p := fun v hv ↦ by
        have nbr' : L.groupNeighbour ctx.point (L.grpOf u) o = (g' : ℕ) + 1 := by
          rw [hu]; exact nbr
        rw [((st.valid.mem_groupNeighbour_iff nbr' v).mp hv).1]
        exact hp u hu
      refine MemSpec.iteCell_nonzero c150 nz
        (MemSpec.mono (q5OffCase_spec rep st npos hp ho h12 nbr Dpos Dle rowsOk (count g' hp')
          (fun v hv ↦ stored v (hp' v hv)) big src srcLow srcBelow list room roomQ
          (by rw [← nbr]; exact c150) c171 c173 c174 c175 iCell jCell c163 c164 c165 c168) ?_)
      rintro k m' ⟨blk, fa, lst, c165', s1, s2, s3, sIn, sV, sQ, sB, s0, grp0, cost⟩
      refine ⟨blk, fa, lst, c165', s1, s2, s3, sIn, sV, sQ, sB, ?_⟩

      have proper : ∀ r ∈ L.groupRecords74 g' row, recStart74 r < recStop74 r ∧ recStop74 r ≤ D :=
        fun r hr ↦ by
          obtain ⟨hg, hm⟩ := (st.valid.mem_groupRecords74 g' row r).mp hr
          exact rowsOk r.2 (hp' r.2 hg) r.1 hm
      have domain : ∀ r ∈ L.groupRecords74 g' row, recStart74 r ≤ D ∧ recStop74 r ≤ D :=
        fun r hr ↦ ⟨(proper r hr).1.le.trans (proper r hr).2, (proper r hr).2⟩
      have nbr0 : L.groupNeighbour ctx.point (L.grpOf s0) o = (g' : ℕ) + 1 := by
        rw [grp0]; exact nbr
      have cnt := count g' hp'
      have hM : (L.groupRecords74 g' row).length ≤ 3 * n ^ 2 := by nlinarith
      have cb := lin (L.groupRecords74 g' row).length n npos hM
        (target74Start (L.groupRecords74 g' row) D) (target74Stop (L.groupRecords74 g' row) D)
        (target74Center ctx.point (L.groupRecords74 g' row) o) (target74Radius o)
        (target74Slab o (ctx.point s0)).1 (target74Slab o (ctx.point s0)).2
        (cellTransverseSlab_positive _ (offset74_distinct h12))
        (fun t ↦ denseCuts74_proper (List.getElem_mem t.isLt)
          (proper _ (List.getElem_mem t.isLt)).1)
        (fun t a ha ↦ st.valid.target74_full h12 nbr0 row t a ha)
        (target74Len (L.groupRecords74 g' row) D) (denseCuts74_len_pos Dpos)
        (denseCuts74_len_le domain)
      have hsrc : q5SrcCost C1 ε L ctx.point row g o =
          q5RecTerm C1 ε n (L.groupRecords74 g' row).length (L.groupSize g') := by
        unfold q5SrcCost
        rw [if_neg h12, dif_neg h0]
      rw [hsrc]
      unfold q5RecTerm
      push_cast at cost cb ⊢
      linarith

public theorem q5OffsetBody_spec {C C1 ε : ℝ} (rep : Q3Contract C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (npos : 1 ≤ n) {g : Fin L.G} {p : Fin L.count}
    (hp : ∀ v, L.grpOf v = g → L.pieceOf v = p) {o : ℕ} (ho : o < 25)
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    (Dpos : 0 < D) (Dle : D ≤ n)
    (rowsOk : ∀ v, L.pieceOf v = p → ∀ r ∈ row v, r.1 < r.2 ∧ r.2 ≤ D)
    (count : ∀ g' : Fin L.G, (∀ v, L.grpOf v = g' → L.pieceOf v = p) →
      2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n)
    (stored : ∀ v, L.pieceOf v = p → LocalRuns order ground (prev v) (row v))
    (big : ground.card ≤ D)
    (src : RowList74 m bS (L.pieceRows74 p row)) (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT)
    (list : RowListBuild74 m bT kT rows0)
    (room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length +
      (q5Interior L g (L.groupSize g)).length * D) ≤ regionBase n .query)
    (c170 : Holds m 170 (25 - o))
    (c171 : Holds m 171 g) (c173 : Holds m 173 p) (c174 : Holds m 174 bS) (c175 : Holds m 175 D)
    (iCell : m (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ)))
    (jCell : m (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ)))
    (c163 : Holds m 163 bT) (c164 : Holds m 164 kT) (c165 : Holds m 165 rows0.length)
    (c168 : Holds m 168 (Nat.clog 2 (6 * n ^ 2 + 1))) :
    MemSpec q5OffsetBody m fun k m' ↦ ∃ blk : List (List (ℕ × ℕ)),
      List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground o s r ∧ r.length ≤ D)
        (q5Interior L g (L.groupSize g)) blk ∧
      RowListBuild74 m' bT kT (rows0 ++ blk) ∧ Holds m' 165 (rows0.length + blk.length) ∧
      m' (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 (o + 1) : ℤ) : ℝ)) ∧
      m' (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 (o + 1) : ℤ) : ℝ)) ∧
      Holds m' 170 (25 - o - 1) ∧
      Same 163 165 m m' ∧ Same 168 169 m m' ∧ Same 171 cstackBase m m' ∧
      Same (regionBase n .input) (regionBase n .sort) m m' ∧
      Same (regionBase n .views) (bT + rows0.length + 1) m m' ∧
      Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blk.map List.length).sum))
        (regionBase n .query) m m' ∧
      Same (segBase n 27) (2 ^ wordWidth 96 n) m m' ∧
      (k : ℝ) ≤ q5RunCost C ε n blk + 163 * L.groupSize g + q5SrcCost C1 ε L ctx.point row g o +
        113 := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have hV : regionBase n .views = 8 * seg n := rfl
  have h27 : segBase n 27 = 27 * seg n := rfl
  have listEnd := list.2.1
  unfold q5OffsetBody
  refine MemSpec.bind (q5DispatchPre_spec st fitW ho c170 c171) ?_
  rintro k₁ m₁ ⟨c154, c150, keep₁, -, rfl⟩
  have tr (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 160 ≤ i) :
      m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := keep₁.read fi li (Or.inr (Nat.zero_le _))
  have same₁ : Same 160 (2 ^ wordWidth 96 n) m m₁ := fun i fi li _ ↦ tr i fi li
  have st₁ : Static74 m₁ ctx L := st.of_same (by omega)
    (same₁.mono (by unfold low74Dir; omega) (by unfold cstackBase; omega))
    (same₁.mono (by omega) (by omega)) (same₁.mono (by omega) (by omega))
  have h1 (i v : ℕ) (h : Holds m i v) (li : 160 ≤ i) (ui : i < 256) : Holds m₁ i v := by
    rw [Holds, tr i (by omega) li]; exact h
  refine MemSpec.bind (q5Cases_spec rep Cpos C1pos lin st₁ npos hp ho Dpos Dle rowsOk count stored
    big (src.of_same (same₁.mono (by omega) (by omega))) srcLow srcBelow
    (list.of_same (same₁.mono (by omega) (by omega))) room roomQ c154 c150
    (h1 _ _ c171 (by omega) (by omega)) (h1 _ _ c173 (by omega) (by omega))
    (h1 _ _ c174 (by omega) (by omega)) (h1 _ _ c175 (by omega) (by omega))
    (by rw [tr 161 (by omega) (by omega)]; exact iCell)
    (by rw [tr 162 (by omega) (by omega)]; exact jCell)
    (h1 _ _ c163 (by omega) (by omega)) (h1 _ _ c164 (by omega) (by omega))
    (h1 _ _ c165 (by omega) (by omega)) (h1 _ _ c168 (by omega) (by omega))) ?_
  rintro k₂ m₂ ⟨blk, fa, lst, c165', s1, s2, s3, sIn, sV, sQ, sB, cost⟩
  have i₂ : m₂ (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ)) := by
    rw [s1.read (by omega) (by omega) (by omega), tr 161 (by omega) (by omega)]; exact iCell
  have j₂ : m₂ (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ)) := by
    rw [s1.read (by omega) (by omega) (by omega), tr 162 (by omega) (by omega)]; exact jCell
  refine MemSpec.bind (q5AdvanceIJ_spec (o := o) (by omega) i₂ j₂) ?_
  rintro k₃ m₃ ⟨i₃, j₃, fr₃, cost₃⟩
  have c170₃ : Holds m₃ 170 (25 - o) := by
    rw [Holds, fr₃ 170 (by omega) (by omega) (by omega) (by omega) (by omega),
      s3.read (by omega) (by omega) (by unfold cstackBase; omega), tr 170 (by omega) (by omega)]
    exact c170
  refine MemSpec.mono (subConstCell_spec (a := 25 - o) (k := 1) c170₃ (by omega) (by omega)
    (by omega) (by omega)) ?_
  rintro k₄ m₄ ⟨rfl, rfl⟩
  have up (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (h0 : i ≠ 155) (h1 : i ≠ 156) (h2 : i ≠ 161)
      (h3 : i ≠ 162) (h4 : i ≠ 170) :
      cellUpdate m₃ 170 (.word (BitVec.ofNat _ (25 - o - 1))) (BitVec.ofNat _ i) =
        m₂ (BitVec.ofNat _ i) := by
    rw [cellUpdate_other _ _ fi (by omega) h4, fr₃ i fi h0 h1 h2 h3]
  have hi (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 256 ≤ i) :
      cellUpdate m₃ 170 (.word (BitVec.ofNat _ (25 - o - 1))) (BitVec.ofNat _ i) =
        m₂ (BitVec.ofNat _ i) := up i fi (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨blk, fa, lst.of_same (fun i fi li ui ↦ hi i fi (by omega)), ?_, ?_, ?_,
    cellUpdate_same _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Holds, up 165 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact c165'
  · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact i₃
  · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact j₃
  · intro i fi li ui
    rw [up i fi (by omega) (by omega) (by omega) (by omega) (by omega), s1.read fi (by omega) ui,
      tr i fi (by omega)]
  · intro i fi li ui
    rw [up i fi (by omega) (by omega) (by omega) (by omega) (by omega), s2.read fi li ui,
      tr i fi (by omega)]
  · intro i fi li ui
    rw [up i fi (by omega) (by omega) (by omega) (by omega) (by omega), s3.read fi (by omega) ui,
      tr i fi (by omega)]
  · intro i fi li ui
    rw [hi i fi (by omega), sIn.read fi li ui, tr i fi (by omega)]
  · intro i fi li ui
    rw [hi i fi (by omega), sV.read fi li ui, tr i fi (by omega)]
  · intro i fi li ui
    rw [hi i fi (by omega), sQ.read fi li ui, tr i fi (by omega)]
  · intro i fi li ui
    rw [hi i fi (by omega), sB.read fi li ui, tr i fi (by omega)]
  · have e3 : (k₃ : ℝ) ≤ 37 := by exact_mod_cast cost₃
    push_cast
    linarith

end step

@[expose] public def q5GroupOffsets : Stmt :=
  .seq (storeConstCell 25 170) (.seq (proj74RealConst 161 (-2)) (.seq (proj74RealConst 162 (-2))
    (whileCell 170 q5OffsetBody)))

section groupLoop
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5RunCost_append (C ε : ℝ) (n : ℕ) (xs ys : List (List (ℕ × ℕ))) :
    q5RunCost C ε n (xs ++ ys) = q5RunCost C ε n xs + q5RunCost C ε n ys := by
  simp [q5RunCost]

@[expose] public def Q5GroupInv (C C1 ε : ℝ) (m0 : Mem (wordWidth 96 n))
    (ctx : Section74Context n) (L : StaticData74 n) (g : Fin L.G) (row : Fin n → List (ℕ × ℕ))
    (D bT kT : ℕ) (prev : Fin n → Set (Fin n)) (order : Fin n ≃ Fin n)
    (ground : Finset (Fin n)) (rows0 : List (List (ℕ × ℕ))) (a0 r : ℕ)
    (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  r ≤ 25 ∧ Holds m 170 r ∧
  m (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 (25 - r) : ℤ) : ℝ)) ∧
  m (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 (25 - r) : ℤ) : ℝ)) ∧
  ∃ blks : List (List (List (ℕ × ℕ))), blks.length = 25 - r ∧
    (∀ o (h : o < blks.length),
      List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground o s r ∧ r.length ≤ D)
        (q5Interior L g (L.groupSize g)) blks[o]) ∧
    RowListBuild74 m bT kT (rows0 ++ blks.flatten) ∧
    Holds m 165 (rows0.length + blks.flatten.length) ∧
    blks.flatten.length = (25 - r) * (q5Interior L g (L.groupSize g)).length ∧
    (blks.flatten.map List.length).sum ≤ (25 - r) * ((q5Interior L g (L.groupSize g)).length * D) ∧
    Same 163 165 m0 m ∧ Same 168 169 m0 m ∧ Same 171 cstackBase m0 m ∧
    Same (regionBase n .input) (regionBase n .sort) m0 m ∧
    Same (regionBase n .views) (bT + rows0.length + 1) m0 m ∧
    Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blks.flatten.map List.length).sum))
      (regionBase n .query) m0 m ∧
    Same (segBase n 27) (2 ^ wordWidth 96 n) m0 m ∧
    (a : ℝ) ≤ a0 + q5RunCost C ε n blks.flatten + (25 - r : ℕ) * (163 * L.groupSize g + 117) +
      ∑ o ∈ Finset.range (25 - r), q5SrcCost C1 ε L ctx.point row g o

public theorem q5GroupOffsets_spec {C C1 ε : ℝ} (rep : Q3Contract C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (npos : 1 ≤ n) {g : Fin L.G} {p : Fin L.count}
    (hp : ∀ v, L.grpOf v = g → L.pieceOf v = p)
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    (Dpos : 0 < D) (Dle : D ≤ n)
    (rowsOk : ∀ v, L.pieceOf v = p → ∀ r ∈ row v, r.1 < r.2 ∧ r.2 ≤ D)
    (count : ∀ g' : Fin L.G, (∀ v, L.grpOf v = g' → L.pieceOf v = p) →
      2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n)
    (stored : ∀ v, L.pieceOf v = p → LocalRuns order ground (prev v) (row v))
    (big : ground.card ≤ D)
    (src : RowList74 m bS (L.pieceRows74 p row)) (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT)
    (list : RowListBuild74 m bT kT rows0)
    (room : rows0.length + 25 * (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length +
      25 * ((q5Interior L g (L.groupSize g)).length * D)) ≤ regionBase n .query)
    (c171 : Holds m 171 g) (c173 : Holds m 173 p) (c174 : Holds m 174 bS) (c175 : Holds m 175 D)
    (c163 : Holds m 163 bT) (c164 : Holds m 164 kT) (c165 : Holds m 165 rows0.length)
    (c168 : Holds m 168 (Nat.clog 2 (6 * n ^ 2 + 1))) :
    MemSpec q5GroupOffsets m fun k m' ↦ ∃ blks : List (List (List (ℕ × ℕ))),
      blks.length = 25 ∧
      (∀ o (h : o < blks.length),
        List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground o s r ∧ r.length ≤ D)
          (q5Interior L g (L.groupSize g)) blks[o]) ∧
      RowListBuild74 m' bT kT (rows0 ++ blks.flatten) ∧
      Holds m' 165 (rows0.length + blks.flatten.length) ∧
      blks.flatten.length = 25 * (q5Interior L g (L.groupSize g)).length ∧
      (blks.flatten.map List.length).sum ≤ 25 * ((q5Interior L g (L.groupSize g)).length * D) ∧
      Same 163 165 m m' ∧ Same 168 169 m m' ∧ Same 171 cstackBase m m' ∧
      Same (regionBase n .input) (regionBase n .sort) m m' ∧
      Same (regionBase n .views) (bT + rows0.length + 1) m m' ∧
      Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blks.flatten.map List.length).sum))
        (regionBase n .query) m m' ∧
      Same (segBase n 27) (2 ^ wordWidth 96 n) m m' ∧
      (k : ℝ) ≤ q5RunCost C ε n blks.flatten + 25 * (163 * L.groupSize g + 117) +
        ∑ o ∈ Finset.range 25, q5SrcCost C1 ε L ctx.point row g o + 12 := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have hV : regionBase n .views = 8 * seg n := rfl
  have hSo : regionBase n .sort = 7 * seg n := rfl
  have h27 : segBase n 27 = 27 * seg n := rfl
  have listEnd := list.2.1
  unfold q5GroupOffsets
  mstep storeConstCell_spec (k := 25) (dst := 170)
  mstep proj74RealConst_spec (dst := 161) (q := -2)
  mstep proj74RealConst_spec (dst := 162) (q := -2)
  set m₁ := cellUpdate (cellUpdate (cellUpdate m 170 (.word (BitVec.ofNat _ 25))) 161
    (.real (((-2 : ℚ)) : ℝ))) 162 (.real (((-2 : ℚ)) : ℝ)) with hm₁
  have t1 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (h1 : i ≠ 161) (h2 : i ≠ 162) (h3 : i ≠ 170) :
      m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [hm₁, cellUpdate_other _ _ fi (by omega) h2, cellUpdate_other _ _ fi (by omega) h1,
      cellUpdate_other _ _ fi (by omega) h3]
  have I0 : ((offsetI74 0 : ℤ) : ℝ) = (((-2 : ℚ)) : ℝ) := by norm_num [offsetI74]
  have J0 : ((offsetJ74 0 : ℤ) : ℝ) = (((-2 : ℚ)) : ℝ) := by norm_num [offsetJ74]
  have intN : (q5Interior L g (L.groupSize g)).length ≤ n := by
    have h1 : (q5Interior L g (L.groupSize g)).length ≤ L.groupSize g := by
      unfold q5Interior
      exact (List.length_filterMap_le _ _).trans (by simp)
    have := L.groupStart_add_groupSize_le g; omega
  refine MemSpec.mono (MemSpec.whileCell_acc
    (Q5GroupInv C C1 ε m ctx L g row D bT kT prev order ground rows0 0) (by omega) ?_ ?_
    (N := 25) (a := 0) ?_) ?_
  · rintro r m' a ⟨hr, c170, -⟩
    exact ⟨by omega, c170⟩
  · rintro r m₂ a ⟨hr, c170, i₂, j₂, blks, bl, typ, lst, c165₂, fl, fs, s1, s2, s3, sIn, sV, sQ,
      sB, clk⟩
    set o := 24 - r with ho
    have hro : 25 - (r + 1) = o := by omega
    rw [hro] at bl i₂ j₂ fl fs clk
    have sm (i : ℕ) (fi : i < 2 ^ wordWidth 96 n)
        (hi : (163 ≤ i ∧ i < 165) ∨ i = 168 ∨ (171 ≤ i ∧ i < 256)) :
        m₂ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
      rcases hi with hi | hi | hi
      · exact s1.read fi hi.1 hi.2
      · subst hi; exact s2.read fi le_rfl (by omega)
      · exact s3.read fi hi.1 (by unfold cstackBase; omega)
    have h2 (i v : ℕ) (h : Holds m i v)
        (hi : (163 ≤ i ∧ i < 165) ∨ i = 168 ∨ (171 ≤ i ∧ i < 256)) : Holds m₂ i v := by
      rw [Holds, sm i (by omega) hi]; exact h
    have st₂ : Static74 m₂ ctx L := st.of_same (by omega)
      (s3.mono (by unfold low74Dir; omega) le_rfl) (sIn.mono le_rfl (by omega))
      (sIn.mono (by omega) (by omega))
    have flen := fl
    have rbEq := runsBefore_append_full rows0 blks.flatten
    have m1 := Nat.mul_le_mul_right (q5Interior L g (L.groupSize g)).length (show o + 1 ≤ 25 by omega)
    have m2 := Nat.mul_le_mul_right ((q5Interior L g (L.groupSize g)).length * D)
      (show o + 1 ≤ 25 by omega)
    have intLe : (q5Interior L g (L.groupSize g)).length * D ≤ n * n :=
      Nat.mul_le_mul intN Dle
    refine MemSpec.mono (q5OffsetBody_spec rep Cpos C1pos lin st₂ npos hp (o := o) (by omega)
      Dpos Dle rowsOk count stored big
      (src.of_same (sV.mono srcLow (by omega)))
      srcLow srcBelow lst (by simp only [List.length_append]; rw [Nat.succ_mul] at m1; omega)
      (by rw [rbEq]; rw [Nat.succ_mul] at m2; omega) (by rw [show 25 - o = r + 1 by omega]; exact c170)
      (h2 _ _ c171 (by omega)) (h2 _ _ c173 (by omega)) (h2 _ _ c174 (by omega))
      (h2 _ _ c175 (by omega)) i₂ j₂ (h2 _ _ c163 (by omega)) (h2 _ _ c164 (by omega))
      (by rw [List.length_append]; exact c165₂) (h2 _ _ c168 (by omega))) ?_
    rintro k m₃ ⟨blk, fa, lst₃, c165₃, i₃, j₃, c170₃, t1', t2', t3', tIn, tV, tQ, tB, cost⟩
    have blen := fa.length_eq
    have bsum := q5_forall₂_sum_le fa
    refine ⟨by omega, by rw [show 25 - o - 1 = r by omega] at c170₃; exact c170₃,
      by rw [show 25 - r = o + 1 by omega]; exact i₃,
      by rw [show 25 - r = o + 1 by omega]; exact j₃,
      blks ++ [blk], by simp only [List.length_append, List.length_singleton]; omega, ?_,
      by simpa [List.flatten_append, List.append_assoc] using lst₃, ?_, ?_, ?_, s1.trans t1',
      s2.trans t2', s3.trans t3', sIn.trans tIn,
      sV.trans (tV.mono le_rfl (by simp only [List.length_append]; omega)), ?_, sB.trans tB, ?_⟩
    · intro o' h'
      simp only [List.length_append, List.length_singleton] at h'
      rcases Nat.lt_or_ge o' blks.length with c | c
      · rw [List.getElem_append_left c]; exact typ o' c
      · have e : o' = blks.length := by omega
        subst e
        rw [List.getElem_append_right (by omega)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [bl]; exact fa
    · simp only [List.flatten_append, List.flatten_singleton, List.length_append] at c165₃ ⊢
      rw [← Nat.add_assoc]; exact c165₃
    · simp only [List.flatten_append, List.flatten_singleton, List.length_append]
      rw [fl, show 25 - r = o + 1 by omega, Nat.succ_mul]; omega
    · simp only [List.flatten_append, List.flatten_singleton, List.map_append, List.sum_append]
      rw [show 25 - r = o + 1 by omega, Nat.succ_mul]
      have : blk.length * D = (q5Interior L g (L.groupSize g)).length * D := by rw [blen]
      omega
    · intro i fi li ui
      simp only [List.flatten_append, List.flatten_singleton, List.map_append,
        List.sum_append] at li
      rw [tQ.read fi (by rw [rbEq]; omega) ui]
      exact sQ.read fi (by omega) ui
    · rw [List.flatten_append, List.flatten_singleton, q5RunCost_append,
        show 25 - r = o + 1 by omega, Finset.sum_range_succ]
      push_cast
      push_cast at clk
      linarith
  · refine ⟨le_rfl, by q5_read [hm₁], ?_, ?_, [], rfl, fun o h ↦ absurd h (by simp), ?_, ?_, by simp,
      by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show 25 - 25 = 0 by rfl, I0]; cell_read [hm₁]
    · rw [show 25 - 25 = 0 by rfl, J0]; cell_read [hm₁]
    · simpa using list.of_same fun i fi li ui ↦ t1 i fi (by omega) (by omega) (by omega)
    · simpa using (show Holds m₁ 165 rows0.length by
        rw [Holds, t1 165 (by omega) (by omega) (by omega) (by omega)]; exact c165)
    · intro i fi li ui; exact t1 i fi (by omega) (by omega) (by omega)
    · intro i fi li ui; exact t1 i fi (by omega) (by omega) (by omega)
    · intro i fi li ui; exact t1 i fi (by omega) (by omega) (by omega)
    · intro i fi li ui; exact t1 i fi (by omega) (by omega) (by omega)
    · intro i fi li ui; exact t1 i fi (by omega) (by omega) (by omega)
    · intro i fi li ui; exact t1 i fi (by simp at li; omega) (by simp at li; omega)
        (by simp at li; omega)
    · intro i fi li ui; exact t1 i fi (by omega) (by omega) (by omega)
    · simp [q5RunCost_nil]
  · rintro k m' ⟨a', ⟨-, c170', -, -, blks, bl, typ, lst, c165', fl, fs, s1, s2, s3, sIn, sV,
      sQ, sB, clk⟩, hk⟩
    simp only [Nat.sub_zero] at bl fl fs clk
    refine ⟨blks, bl, typ, lst, c165', fl, fs, s1, s2, s3, sIn, sV, sQ, sB, ?_⟩
    have e : (k : ℝ) = (a' : ℝ) + 3 := by exact_mod_cast (by omega : k = a' + 3)
    push_cast at clk ⊢
    linarith

end groupLoop

public theorem grow74QueryLoop_constants (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ Q3Contract C ε ∧ CacheLinear C1 ε := by
  obtain ⟨C, Cpos, hC⟩ := query74Target_spec ε hε
  obtain ⟨C1, C1pos, hC1⟩ := cacheBuild74_linear_steps 300 ε hε
  exact ⟨C, C1, Cpos, C1pos, hC, hC1⟩

public theorem q5_outer_kept {w : ℕ} {m m' : Mem w} (h : Same 171 cstackBase m m') :
    Same 176 256 m m' :=
  h.mono (by omega) (by unfold cstackBase; omega)

#print axioms MemSpec.whileCell_acc
#print axioms q5Skip_spec
#print axioms q5Locate_spec
#print axioms q5TargetInit_spec
#print axioms q5_bdIndexSucc_le
#print axioms q5TargetLoop_spec
#print axioms q5Interior_succ
#print axioms q5Pick_mem
#print axioms runsBefore_append_full
#print axioms q5_forall₂_sum_le
#print axioms q5Interior_length_mono
#print axioms q5_cache_of_same
#print axioms target74Cache_cell
#print axioms q5RunCost_snoc
#print axioms q5_static_of_same
#print axioms q5OffTargets_spec
#print axioms q5RecBaseProg_spec
#print axioms q5RecBase_room
#print axioms q5Gather_spec
#print axioms q5OffTail1_spec
#print axioms q5_groupSize_pos
#print axioms q5OffTail2_spec
#print axioms q5OffCase_spec
#print axioms runsBefore_append_replicate_full
#print axioms q5CopyTargets_spec
#print axioms q5_forall₂_replicate
#print axioms q5Interior_mem
#print axioms q5Interior_grp
#print axioms Static74.kind_offset_twelve
#print axioms q5SameCase_spec
#print axioms q5EmptyCase_spec
#print axioms q5RealEq_spec
#print axioms q5_offset_succ
#print axioms q5AdvanceIJ_spec
#print axioms q5DispatchPre_spec
#print axioms q5RunCost_ge
#print axioms q5Cases_spec
#print axioms q5OffsetBody_spec
#print axioms q5RunCost_append
#print axioms q5GroupOffsets_spec
#print axioms grow74QueryLoop_constants
#print axioms q5_outer_kept
#print axioms q5Interior_succ_none
#print axioms q5Interior_succ_some
#print axioms q5Interior_zero
#print axioms q5Pick_none
#print axioms q5Pick_some
#print axioms q5RunCost_nil
#print axioms q5_static_reads

end BaselineAudit
