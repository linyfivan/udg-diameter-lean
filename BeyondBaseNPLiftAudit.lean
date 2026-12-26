module

public import RamStruct
public import BeyondImp033NPCriterionAudit
public import BeyondImp033NPSafeAudit
import all RealRam

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace UDG.Ram.BaseNPLift

section StepsLemmas

variable {S O : Type} {step : S → Action S O} {tape : BitTape}

public theorem steps_zero {s t : S} {c c' : ℕ} (h : Steps step tape s c 0 t c') :
    t = s ∧ c' = c := by
  cases h
  exact ⟨rfl, rfl⟩

public theorem steps_succ_next {s t u : S} {c c' j : ℕ} (h : step s = .next t)
    (seg : Steps step tape s c (j + 1) u c') : Steps step tape t c j u c' := by
  cases seg with
  | next h' rest => rw [h] at h'; cases h'; exact rest
  | read h' _ => rw [h] at h'; cases h'

public theorem steps_det {s t u : S} {c k c₁ c₂ : ℕ} (h₁ : Steps step tape s c k t c₁)
    (h₂ : Steps step tape s c k u c₂) : t = u ∧ c₁ = c₂ := by
  induction h₁ generalizing u c₂ with
  | refl =>
    obtain ⟨rfl, rfl⟩ := steps_zero h₂
    exact ⟨rfl, rfl⟩
  | next h _ ih => exact ih (steps_succ_next h h₂)
  | read h _ ih =>
    cases h₂ with
    | next h' _ => rw [h] at h'; cases h'
    | read h' rest => rw [h] at h'; cases h'; exact ih rest

public theorem steps_split {s t : S} {c c' : ℕ} {j k : ℕ}
    (h : Steps step tape s c (j + k) t c') :
    ∃ u c'', Steps step tape s c j u c'' ∧ Steps step tape u c'' k t c' := by
  induction j generalizing s c with
  | zero => exact ⟨s, c, .refl s c, by simpa using h⟩
  | succ j ih =>
    rw [Nat.add_right_comm] at h
    cases h with
    | next hs rest =>
      obtain ⟨u, c'', h1, h2⟩ := ih rest
      exact ⟨u, c'', .next hs h1, h2⟩
    | read hs rest =>
      obtain ⟨u, c'', h1, h2⟩ := ih rest
      exact ⟨u, c'', .read hs h1, h2⟩

public theorem steps_after {s t u : S} {c c₁ c₂ k j : ℕ} (known : Steps step tape s c k t c₁)
    (h : Steps step tape s c (k + j) u c₂) : Steps step tape t c₁ j u c₂ := by
  obtain ⟨v, c', h1, h2⟩ := steps_split h
  obtain ⟨rfl, rfl⟩ := steps_det known h1
  exact h2

public theorem steps_ret {s t : S} {c c' j : ℕ} {r : O} (hret : step s = .ret r)
    (h : Steps step tape s c j t c') : j = 0 ∧ t = s ∧ c' = c := by
  cases h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | next h' _ => rw [hret] at h'; cases h'
  | read h' _ => rw [hret] at h'; cases h'

public theorem steps_le_of_ret {s t u : S} {c c₁ c₂ k j : ℕ} {r : O}
    (known : Steps step tape s c k t c₁) (hret : step t = .ret r)
    (h : Steps step tape s c j u c₂) : j ≤ k := by
  by_contra hjk
  have h' : Steps step tape s c (k + (j - k)) u c₂ := Steps.len_eq h (by omega)
  have := (steps_ret hret (steps_after known h')).1
  omega

end StepsLemmas

@[expose] public def SegmentGenerated {w : ℕ} (A : Set ℝ) (tape : BitTape) (st : Stmt)
    (σ : Store w) (c k : ℕ) : Prop :=
  ∀ (code : Program) (b : ℕ), Contains code b (st.compile b) →
    ∀ (j : ℕ) (s : MachineState w) (c' : ℕ), j ≤ k →
      Steps (machineStep code) tape (σ.at b) c j s c' → s.store.Reals ⊆ σ.Reals ∪ A

@[expose] public def GeneratesAt {w : ℕ} (A : Set ℝ) (st : Stmt) (σ : Store w) : Prop :=
  ∀ (tape : BitTape) (c k : ℕ) (out : Outcome w),
    Exec tape st σ c k out → SegmentGenerated A tape st σ c k

section Segments

variable {w : ℕ} {A : Set ℝ} {tape : BitTape}

public theorem store_at (σ : Store w) (p : ℕ) : (σ.at p).store = σ := rfl

public theorem chain {X Y Z : Set ℝ} (h₁ : X ⊆ Y ∪ A) (h₂ : Y ⊆ Z ∪ A) : X ⊆ Z ∪ A := by
  intro x hx
  rcases h₁ hx with hy | ha
  · exact h₂ hy
  · exact Or.inr ha

public theorem sg_start {σ : Store w} {code : Program} {b c c' : ℕ} {s : MachineState w}
    (seg : Steps (machineStep code) tape (σ.at b) c 0 s c') : s.store.Reals ⊆ σ.Reals ∪ A := by
  obtain ⟨rfl, -⟩ := steps_zero seg
  exact Set.subset_union_left

public theorem SegmentGenerated.final {st : Stmt} {σ σ' : Store w} {c k c' : ℕ}
    (run : Exec tape st σ c k (.normal σ' c')) (h : SegmentGenerated A tape st σ c k) :
    σ'.Reals ⊆ σ.Reals ∪ A :=
  h st.toProgram 0 st.contains_toProgram k _ _ le_rfl
    (run.compile_correct st.toProgram 0 st.contains_toProgram)

public theorem SegmentGenerated.mono {B : Set ℝ} {st : Stmt} {σ : Store w} {c k : ℕ}
    (sub : A ⊆ B) (h : SegmentGenerated A tape st σ c k) : SegmentGenerated B tape st σ c k :=
  fun code b hc j s c' hj seg ↦ (h code b hc j s c' hj seg).trans (Set.union_subset_union_right _ sub)

public theorem SegmentGenerated.prim_inert {i : Instruction} {σ σ' : Store w} {c : ℕ}
    (inert : i.RealInert = true) (straight : i.IsStraight)
    (step : machineStep #[i] (σ.at 0) = .next (σ'.at 1)) :
    SegmentGenerated A tape (.prim i) σ c 1 := by
  intro code b h j s c' hj seg
  have full : Steps (machineStep code) tape (σ.at b) c 1 (σ'.at (b + 1)) c :=
    (Exec.prim (tape := tape) (c := c) straight step).compile_correct code b h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · exact sg_start seg
  · obtain ⟨rfl, -⟩ := steps_det full seg
    exact (reals_subset_of_inert_step inert step).trans Set.subset_union_left

public theorem SegmentGenerated.primRead {i : Instruction} {σ σ' : Store w} {c : ℕ}
    {resume : Bool → MachineState w} (straight : i.IsStraight)
    (step : machineStep #[i] (σ.at 0) = .readBit resume) (resumed : resume (tape c) = σ'.at 1) :
    SegmentGenerated A tape (.prim i) σ c 1 := by
  intro code b h j s c' hj seg
  have full : Steps (machineStep code) tape (σ.at b) c 1 (σ'.at (b + 1)) (c + 1) :=
    (Exec.primRead (tape := tape) straight step resumed).compile_correct code b h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · exact sg_start seg
  · obtain ⟨rfl, -⟩ := steps_det full seg
    exact (reals_subset_of_read_step step resumed).trans Set.subset_union_left

public theorem SegmentGenerated.ret {src : Register} {σ : Store w} {c : ℕ} {r : ℕ∞}
    (step : machineStep #[.returnFinite src] (σ.at 0) = .ret r) :
    SegmentGenerated A tape (.ret src) σ c 1 := by
  intro code b h j s c' _ seg
  obtain ⟨rfl, rfl, -⟩ := steps_ret ((machineStep_returnFinite σ h.head).trans step) seg
  exact Set.subset_union_left

public theorem SegmentGenerated.retInf {σ : Store w} {c : ℕ} :
    SegmentGenerated A tape .retInf σ c 1 := by
  intro code b h j s c' _ seg
  have hret : machineStep code (σ.at b) = .ret ⊤ := by
    rw [machineStep_returnInfinity σ h.head]
    rfl
  obtain ⟨rfl, rfl, -⟩ := steps_ret hret seg
  exact Set.subset_union_left

public theorem SegmentGenerated.seqNormal {a d : Stmt} {σ σ₁ : Store w} {c c₁ k₁ k₂ : ℕ}
    (runa : Exec tape a σ c k₁ (.normal σ₁ c₁)) (ha : SegmentGenerated A tape a σ c k₁)
    (hd : SegmentGenerated A tape d σ₁ c₁ k₂) :
    SegmentGenerated A tape (.seq a d) σ c (k₁ + k₂) := by
  intro code b h j s c' hj seg
  have hA : Contains code b (a.compile b) := h.left
  have hD : Contains code (b + a.size) (d.compile (b + a.size)) :=
    h.right.congr (by rw [Stmt.length_compile])
  have fullA : Steps (machineStep code) tape (σ.at b) c k₁ (σ₁.at (b + a.size)) c₁ :=
    runa.compile_correct code b hA
  by_cases hj1 : j ≤ k₁
  · exact ha code b hA j s c' hj1 seg
  · have seg' := seg.len_eq (show j = k₁ + (j - k₁) by omega)
    exact chain (hd code (b + a.size) hD (j - k₁) s c' (by omega) (steps_after fullA seg'))
      (ha.final runa)

public theorem SegmentGenerated.seqReturned {a d : Stmt} {σ : Store w} {c k : ℕ}
    (ha : SegmentGenerated A tape a σ c k) : SegmentGenerated A tape (.seq a d) σ c k :=
  fun code b h ↦ ha code b h.left

public theorem SegmentGenerated.iteZeroNormal {t : Register} {x y : Stmt} {σ σ' : Store w}
    {c c' k : ℕ} (test : σ.reg t = some (.word 0)) (runx : Exec tape x σ c k (.normal σ' c'))
    (hx : SegmentGenerated A tape x σ c k) :
    SegmentGenerated A tape (.ite t x y) σ c (k + 2) := by
  intro code b h j s c'' hj seg
  have whole : Steps (machineStep code) tape (σ.at b) c (k + 2)
      (σ'.at (b + (Stmt.ite t x y).size)) c' :=
    (Exec.iteZeroNormal (y := y) test runx).compile_correct code b h
  have h' := h
  simp only [Stmt.compile, List.append_assoc] at h'
  have br := machineStep_branch σ h'.head test
  simp only [ite_true] at br
  have hX : Contains code (b + 1) (x.compile (b + 1)) := h'.right.left.congr (by simp)
  rcases j with _ | j
  · exact sg_start seg
  · by_cases hjk : j ≤ k
    · exact hx code (b + 1) hX j s c'' hjk (steps_succ_next br seg)
    · obtain ⟨rfl, -⟩ := steps_det whole (seg.len_eq (by omega))
      exact hx.final runx

public theorem SegmentGenerated.iteZeroReturned {t : Register} {x y : Stmt} {σ : Store w}
    {c k : ℕ} (test : σ.reg t = some (.word 0)) (hx : SegmentGenerated A tape x σ c k) :
    SegmentGenerated A tape (.ite t x y) σ c (k + 1) := by
  intro code b h j s c'' hj seg
  have h' := h
  simp only [Stmt.compile, List.append_assoc] at h'
  have br := machineStep_branch σ h'.head test
  simp only [ite_true] at br
  have hX : Contains code (b + 1) (x.compile (b + 1)) := h'.right.left.congr (by simp)
  rcases j with _ | j
  · exact sg_start seg
  · exact hx code (b + 1) hX j s c'' (by omega) (steps_succ_next br seg)

public theorem SegmentGenerated.iteNonzero {t : Register} {x y : Stmt} {σ : Store w}
    {c k : ℕ} {v : BitVec w} (test : σ.reg t = some (.word v)) (nz : v ≠ 0)
    (hy : SegmentGenerated A tape y σ c k) :
    SegmentGenerated A tape (.ite t x y) σ c (k + 1) := by
  intro code b h j s c'' hj seg
  have h' := h
  simp only [Stmt.compile, List.append_assoc] at h'
  have br := machineStep_branch σ h'.head test
  simp only [nz, ite_false] at br
  have hY : Contains code (b + 2 + x.size) (y.compile (b + 2 + x.size)) :=
    h'.right.right.right.congr (by simp [Stmt.length_compile]; omega)
  rcases j with _ | j
  · exact sg_start seg
  · exact hy code (b + 2 + x.size) hY j s c'' (by omega) (steps_succ_next br seg)

public theorem SegmentGenerated.loopExit {t : Register} {body : Stmt} {σ : Store w} {c : ℕ}
    (test : σ.reg t = some (.word 0)) : SegmentGenerated A tape (.loop t body) σ c 1 := by
  intro code b h j s c' hj seg
  have whole : Steps (machineStep code) tape (σ.at b) c 1 (σ.at (b + (Stmt.loop t body).size)) c :=
    (Exec.loopExit (tape := tape) (c := c) (body := body) test).compile_correct code b h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · exact sg_start seg
  · obtain ⟨rfl, -⟩ := steps_det whole seg
    exact Set.subset_union_left

public theorem SegmentGenerated.loopNormal {t : Register} {body : Stmt} {σ σ₁ : Store w}
    {c c₁ k₁ k₂ : ℕ} {v : BitVec w} (test : σ.reg t = some (.word v)) (nz : v ≠ 0)
    (runb : Exec tape body σ c k₁ (.normal σ₁ c₁)) (hb : SegmentGenerated A tape body σ c k₁)
    (hl : SegmentGenerated A tape (.loop t body) σ₁ c₁ k₂) :
    SegmentGenerated A tape (.loop t body) σ c (k₁ + 2 + k₂) := by
  intro code b h j s c'' hj seg
  have h' := h
  simp only [Stmt.compile, List.append_assoc] at h'
  have br := machineStep_branch σ h'.head test
  simp only [nz, ite_false] at br
  have hB : Contains code (b + 1) (body.compile (b + 1)) := h'.right.left.congr (by simp)
  have jfetch : code[b + 1 + body.size]? = some (.jump b) := by
    refine Eq.trans ?_ h'.right.right.head
    congr 1
    simp [Stmt.length_compile]
  have jmp := machineStep_jump σ₁ jfetch
  have hb' : Steps (machineStep code) tape (σ.at (b + 1)) c k₁ (σ₁.at (b + 1 + body.size)) c₁ :=
    runb.compile_correct code (b + 1) hB
  have pre : Steps (machineStep code) tape (σ.at b) c (1 + (k₁ + 1)) (σ₁.at b) c₁ :=
    (Steps.single br).trans (hb'.trans (Steps.single jmp))
  rcases j with _ | j
  · exact sg_start seg
  · by_cases hjk : j ≤ k₁
    · exact hb code (b + 1) hB j s c'' hjk (steps_succ_next br seg)
    · have seg' := seg.len_eq (show j + 1 = 1 + (k₁ + 1) + (j - k₁ - 1) by omega)
      exact chain (hl code b h (j - k₁ - 1) s c'' (by omega) (steps_after pre seg'))
        (hb.final runb)

public theorem SegmentGenerated.loopReturned {t : Register} {body : Stmt} {σ : Store w}
    {c k : ℕ} {v : BitVec w} (test : σ.reg t = some (.word v)) (nz : v ≠ 0)
    (hb : SegmentGenerated A tape body σ c k) :
    SegmentGenerated A tape (.loop t body) σ c (k + 1) := by
  intro code b h j s c'' hj seg
  have h' := h
  simp only [Stmt.compile, List.append_assoc] at h'
  have br := machineStep_branch σ h'.head test
  simp only [nz, ite_false] at br
  have hB : Contains code (b + 1) (body.compile (b + 1)) := h'.right.left.congr (by simp)
  rcases j with _ | j
  · exact sg_start seg
  · exact hb code (b + 1) hB j s c'' (by omega) (steps_succ_next br seg)

end Segments

section Main

variable {w : ℕ} {A : Set ℝ}

public theorem ExecU.segmentGenerated {U : Catalogue w}
    (units : ∀ st σ, U st σ → GeneratesAt A st σ) {tape : BitTape} {st : Stmt} {σ : Store w}
    {c k : ℕ} {out : Outcome w} (run : ExecU U tape st σ c k out) :
    SegmentGenerated A tape st σ c k := by
  induction run with
  | unit hu run => exact units _ _ hu _ _ _ _ run
  | prim inert straight step =>
    exact .prim_inert (Instruction.RealFree.inert inert) straight step
  | primRead _ straight step resumed => exact .primRead straight step resumed
  | ret step => exact .ret step
  | retInf => exact .retInf
  | seqNormal ra _ iha ihd => exact .seqNormal ra.toExec iha ihd
  | seqReturned _ iha => exact .seqReturned iha
  | iteZeroNormal test rx ih => exact .iteZeroNormal test rx.toExec ih
  | iteZeroReturned test _ ih => exact .iteZeroReturned test ih
  | iteNonzero test nz _ ih => exact .iteNonzero test nz ih
  | loopExit test => exact .loopExit test
  | loopNormal test nz rb _ ihb ihl => exact .loopNormal test nz rb.toExec ihb ihl
  | loopReturned test nz _ ih => exact .loopReturned test nz ih

public theorem ExecUG.segmentGenerated {U : Catalogue w}
    (units : ∀ st σ, U st σ → GeneratesAt A st σ) {tape : BitTape} {st : Stmt} {σ : Store w}
    {c k : ℕ} {out : Outcome w} (run : ExecUG U tape st σ c k out) :
    SegmentGenerated A tape st σ c k :=
  ExecU.segmentGenerated units run.toExecU

public theorem GeneratesAt.mono {B : Set ℝ} {st : Stmt} {σ : Store w} (sub : A ⊆ B)
    (h : GeneratesAt A st σ) : GeneratesAt B st σ :=
  fun tape c k out run ↦ (h tape c k out run).mono sub

public theorem GeneratesAt.prim_inert {i : Instruction} {σ : Store w}
    (inert : i.RealInert = true) : GeneratesAt A (.prim i) σ := by
  intro tape c k out run
  cases run with
  | prim straight step => exact .prim_inert inert straight step
  | primRead straight step resumed => exact .primRead straight step resumed

public theorem GeneratesAt.prim_realFree {i : Instruction} {σ : Store w}
    (h : i.RealFree = true) : GeneratesAt A (.prim i) σ :=
  .prim_inert (Instruction.RealFree.inert h)

public theorem GeneratesAt.ret {src : Register} {σ : Store w} : GeneratesAt A (.ret src) σ := by
  intro tape c k out run
  cases run with
  | ret step => exact .ret step

public theorem GeneratesAt.retInf {σ : Store w} : GeneratesAt A .retInf σ := by
  intro tape c k out run
  cases run with
  | retInf => exact .retInf

public theorem GeneratesAt.of_realFree {st : Stmt} {σ : Store w} (h : st.RealFree = true) :
    GeneratesAt A st σ :=
  fun _ _ _ _ run ↦
    ExecU.segmentGenerated (U := fun _ _ ↦ False) (fun _ _ f ↦ f.elim) (ExecU.of_realFree h run)

public theorem GeneratesAt.seq {a d : Stmt} {σ : Store w} (ha : GeneratesAt A a σ)
    (hd : ∀ tape c k σ₁ c₁, Exec tape a σ c k (.normal σ₁ c₁) → GeneratesAt A d σ₁) :
    GeneratesAt A (.seq a d) σ := by
  intro tape c k out run
  cases run with
  | seqNormal r₁ r₂ =>
    exact .seqNormal r₁ (ha _ _ _ _ r₁) (hd _ _ _ _ _ r₁ _ _ _ _ r₂)
  | seqReturned r₁ => exact .seqReturned (ha _ _ _ _ r₁)

public theorem GeneratesAt.ite {t : Register} {x y : Stmt} {σ : Store w}
    (hx : σ.reg t = some (.word 0) → GeneratesAt A x σ)
    (hy : ∀ v : BitVec w, σ.reg t = some (.word v) → v ≠ 0 → GeneratesAt A y σ) :
    GeneratesAt A (.ite t x y) σ := by
  intro tape c k out run
  cases run with
  | iteZeroNormal test r => exact .iteZeroNormal test r (hx test _ _ _ _ r)
  | iteZeroReturned test r => exact .iteZeroReturned test (hx test _ _ _ _ r)
  | iteNonzero test nz r => exact .iteNonzero test nz (hy _ test nz _ _ _ _ r)

public theorem GeneratesAt.loop {t : Register} {body : Stmt} {P : Store w → Prop}
    (hbody : ∀ τ (v : BitVec w), P τ → τ.reg t = some (.word v) → v ≠ 0 → GeneratesAt A body τ)
    (pres : ∀ τ (v : BitVec w) tape c k τ' c', P τ → τ.reg t = some (.word v) → v ≠ 0 →
      Exec tape body τ c k (.normal τ' c') → P τ')
    {σ : Store w} (hσ : P σ) : GeneratesAt A (.loop t body) σ := by
  intro tape c k out run
  generalize hst : Stmt.loop t body = st at run
  revert hσ
  induction run with
  | loopExit test => cases hst; intro _; exact .loopExit test
  | loopNormal test nz rb _ _ ihl =>
    cases hst
    intro hσ
    exact .loopNormal test nz rb (hbody _ _ hσ test nz _ _ _ _ rb)
      (ihl rfl (pres _ _ _ _ _ _ _ hσ test nz rb))
  | loopReturned test nz rb _ =>
    cases hst
    intro hσ
    exact .loopReturned test nz (hbody _ _ hσ test nz _ _ _ _ rb)
  | _ => cases hst

public theorem generatesAt_of_safeAtG {st : Stmt} {m : BitVec w → Option (Value w)}
    (hs : SafeAtG (GeneratesAt A) st m) {σ : Store w} (hm : σ.memory = m) :
    GeneratesAt A st σ :=
  fun tape c k out run ↦ ExecUG.segmentGenerated (fun _ _ h ↦ h) (hs tape c σ k out hm run)

end Main

section Lift

variable {w : ℕ} {A : Set ℝ}

public theorem Exec.steps_lt_of_returned {tape : BitTape} {st : Stmt} {σ : Store w} {c k : ℕ}
    {r : ℕ∞} (run : Exec tape st σ c k (.returned r)) {code : Program} {b : ℕ}
    (h : Contains code b (st.compile b)) {j c' : ℕ} {s : MachineState w}
    (seg : Steps (machineStep code) tape (σ.at b) c j s c') : j < k := by
  obtain ⟨s₀, c₀, k', seg₀, ret, rfl⟩ := run.compile_correct code b h
  have := steps_le_of_ret seg₀ ret seg
  omega

public theorem realsBounded_of_prefixCover {K D : ℕ} {C : Set ℚ}
    {U : ∀ n : ℕ, Spec.Input n → Catalogue (wordWidth K n)} {prog : Stmt}
    (cover : NPPrefixCover K U prog)
    (units : ∀ (n : ℕ) (point : Spec.Input n) (st : Stmt) (σ : Store (wordWidth K n)),
      U n point st σ → GeneratesAt (Adm (realLeaves C (wordWidth K n) point) D) st σ) :
    RealsBounded prog.toProgram K D C := by
  intro n point initial init tape m s c seg
  obtain ⟨tape', k, r, -, runUG, seg'⟩ := cover n point initial init tape m s c seg
  have pc0 : initial.pc = 0 := by
    unfold initialState at init
    split_ifs at init
    cases init
    rfl
  have atZero : initial.store.at 0 = initial := by
    cases initial; simp_all [MachineState.store, Store.at]
  rw [← atZero] at seg'
  have hle : m ≤ k :=
    (Exec.steps_lt_of_returned runUG.toExecU.toExec prog.contains_toProgram seg').le
  have hb := ExecUG.segmentGenerated (units n point) runUG prog.toProgram 0
    prog.contains_toProgram m s c hle seg'
  exact hb.trans (Set.union_subset ((initial_reals C init).trans (Adm.mono _ (Nat.zero_le D)))
    subset_rfl)

public theorem realsBoundedFin_of_prefixCover {K D : ℕ} {C : Set ℚ}
    {U : ∀ n : ℕ, Spec.Input n → Catalogue (wordWidth K n)} {prog : Stmt}
    (fin : C.Finite) (cover : NPPrefixCover K U prog)
    (units : ∀ (n : ℕ) (point : Spec.Input n) (st : Stmt) (σ : Store (wordWidth K n)),
      U n point st σ → GeneratesAt (Adm (realLeaves C (wordWidth K n) point) D) st σ) :
    RealsBoundedFin prog.toProgram K D C :=
  ⟨fin, realsBounded_of_prefixCover cover units⟩

public theorem realsBounded_of_baselineRelativeNP {K D : ℕ} {C : Set ℚ} {us : List Stmt}
    {cat : ∀ n : ℕ, Spec.Input n → Catalogue (wordWidth K n)} {prog : Stmt}
    (np : BaselineRelativeNP K us cat prog)
    (units : ∀ (n : ℕ) (point : Spec.Input n) (st : Stmt) (σ : Store (wordWidth K n)),
      cat n point st σ → GeneratesAt (Adm (realLeaves C (wordWidth K n) point) D) st σ) :
    RealsBounded prog.toProgram K D C :=
  realsBounded_of_prefixCover np.cover units

end Lift

section Negative

variable {w : ℕ} {A : Set ℝ}

@[expose] public def emptyStore : Store w := ⟨fun _ ↦ none, fun _ ↦ none⟩

@[expose] public def setR (σ : Store w) (dst : Register) (v : Value w) : Store w :=
  ⟨fun i ↦ if i = dst then some v else σ.reg i, σ.memory⟩

public theorem emptyStore_reals : (emptyStore : Store w).Reals = ∅ := by
  ext x
  simp [Store.Reals, emptyStore]

public theorem one_mem_setR (σ : Store w) : (1 : ℝ) ∈ (setR σ 0 (.real ((1 : ℚ) : ℝ))).Reals :=
  .inl ⟨0, by simp [setR]⟩

public theorem straight_realConst (dst : Register) (q : ℚ) : (Instruction.realConst dst q).IsStraight :=
  trivial

public theorem straight_wordConst (dst : Register) (v : ℕ) : (Instruction.wordConst dst v).IsStraight :=
  trivial

public theorem step_realConst (σ : Store w) (dst : Register) (q : ℚ) :
    machineStep #[.realConst dst q] (σ.at 0) = .next ((setR σ dst (.real (q : ℝ))).at 1) := by
  have single : (#[.realConst dst q] : Program)[(σ.at 0).pc]? = some (.realConst dst q) := rfl
  unfold machineStep
  rw [single]
  simp [setReg, setR, Store.at]

public theorem step_wordConst (σ : Store w) (dst : Register) (v : ℕ) (hv : v < 2 ^ w) :
    machineStep #[.wordConst dst v] (σ.at 0) =
      .next ((setR σ dst (.word (BitVec.ofNat w v))).at 1) := by
  have single : (#[.wordConst dst v] : Program)[(σ.at 0).pc]? = some (.wordConst dst v) := rfl
  unfold machineStep
  rw [single]
  simp [hv, setReg, setR, Store.at]

@[expose] public def σOne : Store w := setR emptyStore 0 (.real ((1 : ℚ) : ℝ))

public theorem σOne_not_bounded (hA : (1 : ℝ) ∉ A) :
    ¬ (σOne : Store w).Reals ⊆ (emptyStore : Store w).Reals ∪ A := by
  intro h
  rcases h (one_mem_setR _) with h0 | h1
  · rw [emptyStore_reals] at h0; exact h0
  · exact hA h1

public theorem seg_one {tape : BitTape} {code : Program} {b c : ℕ}
    (h : Contains code b ((Stmt.prim (.realConst 0 1)).compile b)) :
    Steps (machineStep code) tape ((emptyStore : Store w).at b) c 1 (σOne.at (b + 1)) c :=
  (Exec.prim (tape := tape) (c := c) (straight_realConst 0 1) (step_realConst _ _ _)).compile_correct code b h

@[expose] public def nc1 : Stmt := .seq (.prim (.realConst 0 1)) (.prim (.wordConst 0 0))

@[expose] public def nc1Final : Store w := setR σOne 0 (.word (BitVec.ofNat w 0))

public theorem nc1_run (tape : BitTape) (c : ℕ) :
    Exec tape nc1 (emptyStore : Store w) c 2 (.normal nc1Final c) :=
  .seqNormal (k₁ := 1) (k₂ := 1) (.prim (straight_realConst 0 1) (step_realConst _ _ _))
    (.prim (straight_wordConst 0 0) (step_wordConst _ _ _ (Nat.two_pow_pos w)))

public theorem nc1_final_bounded {tape : BitTape} {c k c' : ℕ} {σ' : Store w}
    (run : Exec tape nc1 emptyStore c k (.normal σ' c')) :
    σ'.Reals ⊆ (emptyStore : Store w).Reals ∪ A := by
  obtain ⟨-, e⟩ := (nc1_run tape c).deterministic run
  cases e
  rintro x (⟨r, hr⟩ | ⟨a, ha⟩)
  · simp only [nc1Final, σOne, setR, emptyStore] at hr
    split_ifs at hr; simp at hr
  · simp [nc1Final, σOne, setR, emptyStore] at ha

public theorem nc1_not_segmentGenerated (hA : (1 : ℝ) ∉ A) (tape : BitTape) (c : ℕ) :
    ¬ SegmentGenerated A tape nc1 (emptyStore : Store w) c 2 := by
  intro h
  exact σOne_not_bounded hA (h nc1.toProgram 0 nc1.contains_toProgram 1 _ _ (by omega)
    (seg_one nc1.contains_toProgram.left))

public theorem nc1_not_generatesAt (hA : (1 : ℝ) ∉ A) :
    ¬ GeneratesAt A nc1 (emptyStore : Store w) :=
  fun h ↦ nc1_not_segmentGenerated hA (fun _ ↦ false) 0 (h _ _ _ _ (nc1_run _ 0))

@[expose] public def nc2 : Stmt := .seq (.prim (.realConst 0 1)) .retInf

public theorem nc2_run (tape : BitTape) (c : ℕ) :
    Exec tape nc2 (emptyStore : Store w) c 2 (.returned ⊤) :=
  .seqNormal (k₁ := 1) (k₂ := 1) (.prim (straight_realConst 0 1) (step_realConst _ _ _)) .retInf

public theorem nc2_no_normal {tape : BitTape} {c k c' : ℕ} {σ' : Store w} :
    ¬ Exec tape nc2 emptyStore c k (.normal σ' c') := by
  intro run
  obtain ⟨-, e⟩ := (nc2_run tape c).deterministic run
  cases e

public theorem nc2_not_segmentGenerated (hA : (1 : ℝ) ∉ A) (tape : BitTape) (c : ℕ) :
    ¬ SegmentGenerated A tape nc2 (emptyStore : Store w) c 2 := by
  intro h
  exact σOne_not_bounded hA (h nc2.toProgram 0 nc2.contains_toProgram 1 _ _ (by omega)
    (seg_one nc2.contains_toProgram.left))

public theorem nc2_not_generatesAt (hA : (1 : ℝ) ∉ A) :
    ¬ GeneratesAt A nc2 (emptyStore : Store w) :=
  fun h ↦ nc2_not_segmentGenerated hA (fun _ ↦ false) 0 (h _ _ _ _ (nc2_run _ 0))

@[expose] public def nc3a : Stmt := .prim (.wordConst 0 0)

@[expose] public def nc3 : Stmt := .seq nc3a (.prim (.realConst 0 1))

public theorem nc3a_generatesAt : GeneratesAt A nc3a (emptyStore : Store w) :=
  .prim_realFree rfl

@[expose] public def σZero : Store w := setR emptyStore 0 (.word (BitVec.ofNat w 0))

public theorem nc3_steps (tape : BitTape) (c : ℕ) :
    Steps (machineStep nc3.toProgram) tape ((emptyStore : Store w).at 0) c 2
      ((setR σZero 0 (.real ((1 : ℚ) : ℝ))).at 2) c :=
  (Exec.seqNormal (k₁ := 1) (k₂ := 1)
    (.prim (straight_wordConst 0 0) (step_wordConst _ _ _ (Nat.two_pow_pos w)))
    (.prim (straight_realConst 0 1) (step_realConst _ _ _))).compile_correct nc3.toProgram 0 nc3.contains_toProgram

public theorem nc3_not_generatesAt (hA : (1 : ℝ) ∉ A) :
    ¬ GeneratesAt A nc3 (emptyStore : Store w) := by
  intro h
  have run : Exec (fun _ ↦ false) nc3 (emptyStore : Store w) 0 2
      (.normal (setR σZero 0 (.real ((1 : ℚ) : ℝ))) 0) :=
    .seqNormal (k₁ := 1) (k₂ := 1) (.prim (straight_wordConst 0 0) (step_wordConst _ _ _ (Nat.two_pow_pos w)))
      (.prim (straight_realConst 0 1) (step_realConst _ _ _))
  have hb := h _ _ _ _ run nc3.toProgram 0 nc3.contains_toProgram 2 _ _ le_rfl (nc3_steps _ 0)
  rcases hb (one_mem_setR _) with h0 | h1
  · rw [emptyStore_reals] at h0; exact h0
  · exact hA h1

public theorem nc3a_unbounded_fails (hA : (1 : ℝ) ∉ A) :
    ¬ ∀ (code : Program) (b : ℕ), Contains code b (nc3a.compile b) →
      ∀ (j : ℕ) (s : MachineState w) (c' : ℕ),
        Steps (machineStep code) (fun _ ↦ false) ((emptyStore : Store w).at b) 0 j s c' →
          s.store.Reals ⊆ (emptyStore : Store w).Reals ∪ A := by
  intro h
  have hb := h nc3.toProgram 0 nc3.contains_toProgram.left 2 _ _ (nc3_steps _ 0)
  rcases hb (one_mem_setR _) with h0 | h1
  · rw [emptyStore_reals] at h0; exact h0
  · exact hA h1

end Negative

end UDG.Ram.BaseNPLift

section Audit
open UDG.Ram UDG.Ram.BaseNPLift
#print axioms steps_det
#print axioms steps_split
#print axioms steps_after
#print axioms steps_ret
#print axioms steps_le_of_ret
#print axioms SegmentGenerated.prim_inert
#print axioms SegmentGenerated.primRead
#print axioms SegmentGenerated.ret
#print axioms SegmentGenerated.retInf
#print axioms SegmentGenerated.seqNormal
#print axioms SegmentGenerated.seqReturned
#print axioms SegmentGenerated.iteZeroNormal
#print axioms SegmentGenerated.iteZeroReturned
#print axioms SegmentGenerated.iteNonzero
#print axioms SegmentGenerated.loopExit
#print axioms SegmentGenerated.loopNormal
#print axioms SegmentGenerated.loopReturned
#print axioms SegmentGenerated.final
#print axioms ExecU.segmentGenerated
#print axioms ExecUG.segmentGenerated
#print axioms GeneratesAt.prim_inert
#print axioms GeneratesAt.prim_realFree
#print axioms GeneratesAt.ret
#print axioms GeneratesAt.retInf
#print axioms GeneratesAt.of_realFree
#print axioms GeneratesAt.seq
#print axioms GeneratesAt.ite
#print axioms GeneratesAt.loop
#print axioms GeneratesAt.mono
#print axioms generatesAt_of_safeAtG
#print axioms Exec.steps_lt_of_returned
#print axioms realsBounded_of_prefixCover
#print axioms realsBoundedFin_of_prefixCover
#print axioms realsBounded_of_baselineRelativeNP
#print axioms nc1_final_bounded
#print axioms nc1_not_segmentGenerated
#print axioms nc1_not_generatesAt
#print axioms nc2_no_normal
#print axioms nc2_not_segmentGenerated
#print axioms nc2_not_generatesAt
#print axioms nc3a_generatesAt
#print axioms nc3_not_generatesAt
#print axioms nc3a_unbounded_fails
end Audit
