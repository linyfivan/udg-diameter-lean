module

public import BeyondImp038OpMachineAudit
public import BeyondImp036TypeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038Capacity
open Finset BaselineAudit UDG.Ram BeyondImp038PersistentOr BeyondImp038DenseOp BeyondImp038Arena
  BeyondImp038NsLayout BeyondImp038PotentialBridge BeyondImp038OpMachine BeyondImp038Dict
  BeyondImp038StepMachine BeyondImp038SrcMachine BeyondImp038OrMachine

public theorem orRec_cnt_succ_le38 (h : ℕ) :
    ∀ (k a b : ℕ) (st : PState), (orRec h k a b st).cnt + 1 ≤ 2 ^ (h + 1) := by
  induction h with
  | zero => intro k a b st; simp only [orRec]; split <;> simp
  | succ h ih =>
    intro k a b st
    have key : ∀ x y : ℕ, x + 1 ≤ 2 ^ (h + 1) → y + 1 ≤ 2 ^ (h + 1) →
        1 + x + y + 1 ≤ 2 ^ (h + 1 + 1) := by
      intro x y hx hy; rw [pow_succ 2 (h + 1)]; omega
    simp only [orRec]
    split
    · have : 2 ^ 1 ≤ 2 ^ (h + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only; omega
    · exact key _ _ (ih _ _ _ _) (ih _ _ _ _)

public theorem orRec_cnt_le_full_tree38 (h k a b : ℕ) (st : PState) :
    (orRec h k a b st).cnt ≤ 2 ^ (h + 1) - 1 := by
  have := orRec_cnt_succ_le38 h k a b st
  omega

public theorem orRun38_cnt_le38 (H : ℕ) :
    ∀ (rs : List (ℕ × ℕ)) (st : PState), (orRun38 H rs st).2.2 ≤ rs.length * (2 ^ (H + 1) - 1)
  | [], st => by simp [orRun38]
  | ab :: rs, st => by
    have h1 := orRec_cnt_le_full_tree38 H 0 ab.1 ab.2 st
    have h2 := orRun38_cnt_le38 H rs (orRec H 0 ab.1 ab.2 st).st
    have e : (orRun38 H (ab :: rs) st).2.2 =
        (orRec H 0 ab.1 ab.2 st).cnt + (orRun38 H rs (orRec H 0 ab.1 ab.2 st).st).2.2 := rfl
    rw [e, List.length_cons, Nat.add_mul, one_mul]
    omega

public theorem denseOp38_workOr_le38 (q : DenseReq38) (st : PState) (hU : q.ordU.length = q.N) :
    (denseOp38 q st).workOr ≤ q.N * (2 ^ (q.H + 1) - 1) := by
  refine (orRun38_cnt_le38 q.H _ _).trans (le_of_eq ?_)
  simp [hU]

public theorem denseOp38_work3_le38 {P : List Call} (q : DenseReq38) (A B : ℕ → ℕ → Bool)
    (st : PState) (hok : ReqOK38 q A B) (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P)
    (good : Good P st) :
    (denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr ≤
      2 * q.N + 2 * q.H * (q.evA.length + q.evB.length) + q.N * (2 ^ (q.H + 1) - 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, wA, wB, -⟩ := denseOp38_spec q A B st hok hP good
  have wO := denseOp38_workOr_le38 q st (by simpa using hok.permU.length_eq)
  have e : 2 * q.H * (q.evA.length + q.evB.length) =
      2 * q.H * q.evA.length + 2 * q.H * q.evB.length := by ring
  omega

public theorem capArith38 {Z H N E : ℕ} (hZ : 1 ≤ Z) (hN : N ≤ Z) (hHZ : 2 ^ H ≤ Z)
    (hE : E ≤ 4 * Z ^ 2) :
    2 * N + 2 * H * E + N * (2 ^ (H + 1) - 1) ≤ visitBound38 Z H := by
  have p : 2 ^ (H + 1) = 2 * 2 ^ H := by rw [pow_succ]; ring
  have m1 : N * (2 ^ (H + 1) - 1) ≤ Z * (2 * Z - 1) := Nat.mul_le_mul hN (by omega)
  have m2 : H * E ≤ H * (4 * Z ^ 2) := Nat.mul_le_mul_left _ hE
  have e1 : 2 * H * E = 2 * (H * E) := by ring
  have e2 : H * (4 * Z ^ 2) = 4 * (H * Z ^ 2) := by ring
  have e3 : 4 * Z ^ 2 * (1 + 2 * H) = 4 * Z ^ 2 + 8 * (H * Z ^ 2) := by ring
  have z2 : Z ≤ Z ^ 2 := Nat.le_self_pow (by norm_num) Z
  unfold visitBound38
  omega

public theorem zz38_basic (n : ℕ) {H : ℕ} (hH : H ≤ Nat.clog 2 (n + 2)) :
    n + 2 ≤ zz38 n ∧ 2 ^ H ≤ zz38 n ∧ 1 ≤ zz38 n := by
  have h1 : n + 2 ≤ zz38 n := Nat.le_pow_clog (by norm_num) _
  exact ⟨h1, Nat.pow_le_pow_right (by norm_num) hH, by omega⟩

public theorem denseOp38_capacity_work_le {n : ℕ} {P : List Call} {q : DenseReq38}
    {A B : ℕ → ℕ → Bool} {st : PState}
    (hN : q.N ≤ zz38 n) (hH : q.H ≤ Nat.clog 2 (n + 2))
    (hE : q.evA.length + q.evB.length ≤ 4 * zz38 n ^ 2)
    (hok : ReqOK38 q A B) (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) (good : Good P st) :
    (denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr ≤
      visitBound38 (zz38 n) q.H := by
  obtain ⟨-, hHZ, hZ⟩ := zz38_basic n hH
  exact (denseOp38_work3_le38 q A B st hok hP good).trans (capArith38 hZ hN hHZ hE)

public theorem denseOp38_capacity_work_le_n {n : ℕ} {P : List Call} {q : DenseReq38}
    {A B : ℕ → ℕ → Bool} {st : PState}
    (hN : q.N ≤ n) (hH : q.H ≤ Nat.clog 2 (n + 2))
    (hE : q.evA.length + q.evB.length ≤ 4 * zz38 n ^ 2)
    (hok : ReqOK38 q A B) (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) (good : Good P st) :
    (denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr ≤
      visitBound38 (zz38 n) q.H :=
  denseOp38_capacity_work_le (by have := (zz38_basic n hH).1; omega) hH hE hok hP good

public theorem visitBound38_mono {Z H H' : ℕ} (h : H ≤ H') : visitBound38 Z H ≤ visitBound38 Z H' := by
  unfold visitBound38
  have : 4 * Z ^ 2 * (1 + 2 * H) ≤ 4 * Z ^ 2 * (1 + 2 * H') := Nat.mul_le_mul_left _ (by omega)
  omega

public theorem nsLife38_step {Q a V W : ℕ} (hQ : Q ≤ 3 * a * V) (hW : W ≤ V) :
    Q + 3 * W ≤ 3 * (a + 1) * V := by
  have e : 3 * (a + 1) * V = 3 * a * V + 3 * V := by ring
  omega

public theorem nsLife38_init (V : ℕ) : (0 : ℕ) ≤ 3 * 0 * V := Nat.zero_le _

public theorem nsLife38_cap {n : ℕ} (hn : 32 ≤ n) {Q a V W : ℕ} (hQ : Q ≤ 3 * a * V) (hW : W ≤ V)
    (hV : V ≤ visitBound38 (zz38 n) (Nat.clog 2 (n + 2))) (ha : a ≤ 5 * zz38 n) :
    Q + 3 * W ≤ 3 * zz38 n ^ 6 := by
  obtain ⟨z, hl, -⟩ := zz38_facts hn
  have h1 := nsLife38_step hQ hW
  have h2 := lifetime38_lt (Z := zz38 n) (A := a + 1) (V := V) (I := (a + 1) * V) (by omega)
    (by omega) (hV.trans (visitBound38_le hl).2) le_rfl
  have e : 3 * (a + 1) * V = 3 * ((a + 1) * V) := by ring
  omega

public theorem nsLife38_cap_delta {n : ℕ} (hn : 32 ≤ n) {Q a V W Δ : ℕ} (hQ : Q ≤ 3 * a * V)
    (hW : W ≤ V) (hV : V ≤ visitBound38 (zz38 n) (Nat.clog 2 (n + 2))) (ha : a ≤ 5 * Δ)
    (hΔ : Δ ≤ n) : Q + 3 * W ≤ 3 * zz38 n ^ 6 := by
  have := (zz38_basic n (le_refl (Nat.clog 2 (n + 2)))).1
  exact nsLife38_cap hn hQ hW hV (by omega)

public theorem denseOp38_cumulative38 {n : ℕ} (hn : 32 ≤ n) {P : List Call} {q : DenseReq38}
    {A B : ℕ → ℕ → Bool} {st : PState} (hN : q.N ≤ zz38 n) (hH : q.H ≤ Nat.clog 2 (n + 2))
    (hE : q.evA.length + q.evB.length ≤ 4 * zz38 n ^ 2)
    (hok : ReqOK38 q A B) (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) (good : Good P st)
    {Q a : ℕ} (hQ : Q ≤ 3 * a * visitBound38 (zz38 n) (Nat.clog 2 (n + 2))) (ha : a ≤ 5 * zz38 n) :
    Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
        3 * zz38 n ^ 6 ∧
      Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
        3 * (a + 1) * visitBound38 (zz38 n) (Nat.clog 2 (n + 2)) := by
  have hW := (denseOp38_capacity_work_le hN hH hE hok hP good).trans (visitBound38_mono hH)
  exact ⟨nsLife38_cap hn hQ hW le_rfl ha, nsLife38_step hQ hW⟩

public theorem opHeaderFit38 {n N H : ℕ} (hn : 32 ≤ n) (hN : N ≤ zz38 n)
    (hH : H ≤ Nat.clog 2 (n + 2)) :
    3 * N + 2 + (N + 1) * 2 ^ H + (N + 2) ≤ stride38 n := by
  obtain ⟨z, -⟩ := zz38_facts hn
  obtain ⟨-, hHZ, -⟩ := zz38_basic n hH
  set Z := zz38 n with hZ
  have m : (N + 1) * 2 ^ H ≤ (Z + 1) * Z := Nat.mul_le_mul (by omega) hHZ
  have e : (Z + 1) * Z = Z * Z + Z := by ring
  have zz : 64 * Z ≤ Z * Z := Nat.mul_le_mul_right _ z
  have p3 : Z * Z * Z = Z ^ 3 := by ring
  have z3 : Z * Z * 2 ≤ Z * Z * Z := Nat.mul_le_mul_left _ (by omega)
  have p16 : Z ^ 3 ≤ Z ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold stride38
  rw [← hZ]
  omega

public theorem opIn38_fit38 {n : ℕ} {q : DenseReq38} (hn : 32 ≤ n) (hN : q.N ≤ zz38 n)
    (hH : q.H ≤ Nat.clog 2 (n + 2)) : 3 * q.N + 2 + (q.N + 1) * 2 ^ q.H ≤ stride38 n := by
  have := opHeaderFit38 hn hN hH
  omega

public theorem descRegion38_low (n t g : ℕ) {a : ℕ} (ha : a < 160) :
    a < segBase n arenaSeg38 ∧ ¬ InHeader38 n a ∧ ¬ InNs38 n t g a ∧ ¬ InWs38 n a := by
  obtain ⟨e37, e38, -, -, s256⟩ := seg38_facts n
  have low : a < segBase n arenaSeg38 := by rw [e37]; omega
  refine ⟨low, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · unfold InHeader38 at h; omega
  · unfold InNs38 nsBase38 at h; omega
  · unfold InWs38 wsBase38 at h; rw [e38] at h; omega

@[expose] public def opBase38 (b H N E LU : ℕ) : ℕ :=
  570 * N + 129 * E + 40 * (H * E) + 200 + (2100 * b + 960) * (4 * N + 2 + 2 * H * E + 2 * H * (2 * LU))

public theorem denseOp38_cost_cache_le38 {P : List Call} (b : ℕ) (q : DenseReq38)
    (A B : ℕ → ℕ → Bool) (st : PState) (hok : ReqOK38 q A B)
    (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) (good : Good P st) {k : ℕ}
    (hk : k ≤ opCost38 b q.H q.N q.evA.length q.evB.length (denseOp38 q st).workA
      (denseOp38 q st).workB (denseOp38 q st).workOr (denseOp38 q st).workDesc) :
    k + (2100 * b + 960) * (2 * st.cache.length) ≤
      opBase38 b q.H q.N (q.evA.length + q.evB.length) (LU38 q.H (ucols38 q A B)) +
        (2100 * b + 960) * (2 * (denseOp38 q st).st.cache.length) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hW⟩ := denseOp38_spec q A B st hok hP good
  have c1 := opCost38_le b q.H q.N q.evA.length q.evB.length (denseOp38 q st).workA
    (denseOp38 q st).workB (denseOp38 q st).workOr (denseOp38 q st).workDesc
  have c2 := Nat.mul_le_mul_left (2100 * b + 960) hW
  unfold opBase38
  set K := 2100 * b + 960
  set W := (denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr +
    (denseOp38 q st).workDesc
  set X := 4 * q.N + 2 + 2 * q.H * (q.evA.length + q.evB.length) +
    2 * q.H * (2 * LU38 q.H (ucols38 q A B))
  have e1 : K * (W + 2 * st.cache.length) = K * W + K * (2 * st.cache.length) := by ring
  have e2 : K * (X + 2 * (denseOp38 q st).st.cache.length) =
      K * X + K * (2 * (denseOp38 q st).st.cache.length) := by ring
  omega

public theorem potential_shift38 {k K X M M' Φ Ψ Φ' Ψ' c : ℕ}
    (h : k + K * (2 * M) ≤ X + K * (2 * M')) (e : M = Φ + Ψ) (e' : M' = Φ' + Ψ') (hc : Ψ' ≤ c) :
    k + K * (2 * Φ) ≤ X + K * (2 * Φ') + K * (2 * c) := by
  have m1 : K * (2 * Φ) ≤ K * (2 * M) := Nat.mul_le_mul_left _ (by omega)
  have m2 : K * (2 * M') ≤ K * (2 * Φ') + K * (2 * c) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  omega

section Potential
variable {V : Type*} [DecidableEq V]

public theorem denseOp38M_realPotential_le {G : SimpleGraph V} {M₁ M₂ : Set V} {rows : List V}
    {R : Finset ℤ} {C : Finset V} (b : ℕ) (q : DenseReq38) (A B : ℕ → ℕ → Bool) (st : PState)
    (hok : ReqOK38 q A B) (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ allowedCalls38 G M₁ M₂ rows R C)
    (good : Good (allowedCalls38 G M₁ M₂ rows R C) st) (hs : StOK38 q.H st) {k : ℕ}
    (hk : k ≤ opCost38 b q.H q.N q.evA.length q.evB.length (denseOp38 q st).workA
      (denseOp38 q st).workB (denseOp38 q st).workOr (denseOp38 q st).workDesc) :
    StOK38 q.H (denseOp38 q st).st ∧
    k + (2100 * b + 960) * (2 * realEntries38 rows st) ≤
      opBase38 b q.H q.N (q.evA.length + q.evB.length) (LU38 q.H (ucols38 q A B)) +
        (2100 * b + 960) * (2 * realEntries38 rows (denseOp38 q st).st) +
        (2100 * b + 960) * (2 * (2 ^ (q.H + 1) - 1)) := by
  have hs' := denseOp38_node_domain q st hs
  have g' := (denseOp38_spec q A B st hok hP good).1
  refine ⟨hs', potential_shift38 (denseOp38_cost_cache_le38 b q A B st hok hP good hk)
    (cache_length_eq38 rows st) (cache_length_eq38 rows (denseOp38 q st).st) ?_⟩
  exact padEntries_le38 g' hs'.2

public theorem denseOp38M_realPotential_le_n {n : ℕ} {G : SimpleGraph V} {M₁ M₂ : Set V}
    {rows : List V} {R : Finset ℤ} {C : Finset V} (b : ℕ) (q : DenseReq38) (A B : ℕ → ℕ → Bool)
    (st : PState) (hH : q.H ≤ Nat.clog 2 (n + 2)) (hok : ReqOK38 q A B)
    (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ allowedCalls38 G M₁ M₂ rows R C)
    (good : Good (allowedCalls38 G M₁ M₂ rows R C) st) (hs : StOK38 q.H st) {k : ℕ}
    (hk : k ≤ opCost38 b q.H q.N q.evA.length q.evB.length (denseOp38 q st).workA
      (denseOp38 q st).workB (denseOp38 q st).workOr (denseOp38 q st).workDesc) :
    k + (2100 * b + 960) * (2 * realEntries38 rows st) ≤
      570 * q.N + 129 * (q.evA.length + q.evB.length) +
        40 * (q.H * (q.evA.length + q.evB.length)) + 200 +
        (2100 * b + 960) * (4 * q.N + 2 + 2 * q.H * (q.evA.length + q.evB.length) +
          4 * q.H * LU38 q.H (ucols38 q A B) + 8 * n + 14) +
        (2100 * b + 960) * (2 * realEntries38 rows (denseOp38 q st).st) := by
  have h := (denseOp38M_realPotential_le b q A B st hok hP good hs hk).2
  have p1 : 2 ^ (q.H + 1) ≤ 2 ^ (Nat.clog 2 (n + 2) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p2 := pow_ell_succ_le38 n
  have m : (2100 * b + 960) * (2 * (2 ^ (q.H + 1) - 1)) ≤ (2100 * b + 960) * (8 * n + 14) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold opBase38 at h
  set K := 2100 * b + 960
  set E := q.evA.length + q.evB.length
  set L := LU38 q.H (ucols38 q A B)
  have e : K * (4 * q.N + 2 + 2 * q.H * E + 4 * q.H * L + 8 * n + 14) =
      K * (4 * q.N + 2 + 2 * q.H * E + 2 * q.H * (2 * L)) + K * (8 * n + 14) := by ring
  omega

public theorem opBase38_poly38 {n N H ℓ LA LB LU : ℕ} (hN : N ≤ n) (hH : H ≤ ℓ) :
    opBase38 (7 * ℓ) H N (2 * (LA + LB)) LU + (2100 * (7 * ℓ) + 960) * (8 * n + 14) ≤
      500000 * (ℓ + 1) ^ 2 * (1 + n + LA + LB + LU) := by
  unfold opBase38
  set x := ℓ + 1 with hx
  have x1 : 1 ≤ x := by omega
  have hK : 2100 * (7 * ℓ) + 960 ≤ 15660 * x := by omega
  have hHx : H ≤ x := by omega
  have hE : H * (LA + LB) ≤ x * (LA + LB) := Nat.mul_le_mul_right _ hHx
  have hU : H * LU ≤ x * LU := Nat.mul_le_mul_right _ hHx
  have hin : 4 * N + 2 + 2 * H * (2 * (LA + LB)) + 2 * H * (2 * LU) + (8 * n + 14) ≤
      12 * n + 16 + 4 * (x * (LA + LB)) + 4 * (x * LU) := by
    have e1 : 2 * H * (2 * (LA + LB)) = 4 * (H * (LA + LB)) := by ring
    have e2 : 2 * H * (2 * LU) = 4 * (H * LU) := by ring
    omega
  have m := Nat.mul_le_mul hK hin
  have xx : x ≤ x * x := Nat.le_mul_self x
  have a1 : x * n ≤ x * x * n := Nat.mul_le_mul_right _ xx
  have a2 : n ≤ x * x * n := by nlinarith
  have a3 : LA + LB ≤ x * x * (LA + LB) := by nlinarith
  have a4 : x * (LA + LB) ≤ x * x * (LA + LB) := Nat.mul_le_mul_right _ xx
  have a5 : 1 ≤ x * x := by nlinarith
  have a6 : H * (2 * (LA + LB)) ≤ 2 * (x * (LA + LB)) := by nlinarith
  have hx2 : x ^ 2 = x * x := by ring
  rw [hx2]
  nlinarith

public theorem denseOp38M_realPotential_poly {n : ℕ} {G : SimpleGraph V} {M₁ M₂ : Set V}
    {rows : List V} {R : Finset ℤ} {C : Finset V} (q : DenseReq38) (A B : ℕ → ℕ → Bool)
    (st : PState) (hH : q.H ≤ Nat.clog 2 (n + 2)) (hN : q.N ≤ n) {LA LB : ℕ}
    (hev : q.evA.length + q.evB.length = 2 * (LA + LB)) (hok : ReqOK38 q A B)
    (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ allowedCalls38 G M₁ M₂ rows R C)
    (good : Good (allowedCalls38 G M₁ M₂ rows R C) st) (hs : StOK38 q.H st) {k : ℕ}
    (hk : k ≤ opCost38 (keyBits38 n) q.H q.N q.evA.length q.evB.length (denseOp38 q st).workA
      (denseOp38 q st).workB (denseOp38 q st).workOr (denseOp38 q st).workDesc) :
    k + (2100 * keyBits38 n + 960) * (2 * realEntries38 rows st) ≤
      500000 * (Nat.clog 2 (n + 2) + 1) ^ 2 * (1 + n + LA + LB + LU38 q.H (ucols38 q A B)) +
        (2100 * keyBits38 n + 960) * (2 * realEntries38 rows (denseOp38 q st).st) := by
  have h := (denseOp38M_realPotential_le (keyBits38 n) q A B st hok hP good hs hk).2
  have p1 : 2 ^ (q.H + 1) ≤ 2 ^ (Nat.clog 2 (n + 2) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have p2 := pow_ell_succ_le38 n
  have m : (2100 * keyBits38 n + 960) * (2 * (2 ^ (q.H + 1) - 1)) ≤
      (2100 * keyBits38 n + 960) * (8 * n + 14) := Nat.mul_le_mul_left _ (by omega)
  have poly := opBase38_poly38 (n := n) (LU := LU38 q.H (ucols38 q A B)) (LA := LA) (LB := LB) hN hH
  rw [hev] at h
  unfold keyBits38 at h m ⊢
  omega

end Potential

section Machine
variable {n t g b : ℕ}

set_option maxHeartbeats 4000000 in

public theorem denseOp38M_capacity_potential {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {M₁ M₂ : Set V} {rows : List V} {R : Finset ℤ} {C : Finset V}
    (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b) {q : DenseReq38}
    (hH : q.H ≤ Nat.clog 2 (n + 2)) (hN : q.N ≤ zz38 n)
    (hE : q.evA.length + q.evB.length ≤ 4 * zz38 n ^ 2) {EA EB OA OB OU : ℕ}
    (inp : OpIn38 n q EA EB OA OB OU) {A B : ℕ → ℕ → Bool} (hok : ReqOK38 q A B)
    (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ allowedCalls38 G M₁ M₂ rows R C) {st : PState}
    (good : Good (allowedCalls38 G M₁ M₂ rows R C) st) (hs : StOK38 q.H st)
    {cD cC Q a : ℕ} {m : Mem (wordWidth 96 n)} (mem : OpMem38 m n t g q EA EB OA OB OU)
    (rep : DictRep38 (nsDictS38 n t g b) m st cD cC) (bud : NsBudget38 b Q cD cC st)
    (hQ : Q ≤ 3 * a * visitBound38 (zz38 n) (Nat.clog 2 (n + 2))) (ha : a ≤ 5 * zz38 n) :
    MemSpec (denseOp38M n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m
      fun k m' ↦ ∃ cD' cC',
      DictRep38 (nsDictS38 n t g b) m' (denseOp38 q st).st cD' cC' ∧
      Good (allowedCalls38 G M₁ M₂ rows R C) (denseOp38 q st).st ∧
      StOK38 q.H (denseOp38 q st).st ∧
      NsBudget38 b (Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB +
        (denseOp38 q st).workOr)) cD' cC' (denseOp38 q st).st ∧
      Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
        3 * (a + 1) * visitBound38 (zz38 n) (Nat.clog 2 (n + 2)) ∧
      (∀ r < 2 ^ q.H, Holds m' (nsV38 n t g + r) 0) ∧
      Only (fun x ↦ InNs38 n t g x ∨ InHeader38 n x) m m' ∧
      k + (2100 * b + 960) * (2 * realEntries38 rows st) ≤
        opBase38 b q.H q.N (q.evA.length + q.evB.length) (LU38 q.H (ucols38 q A B)) +
          (2100 * b + 960) * (2 * realEntries38 rows (denseOp38 q st).st) +
          (2100 * b + 960) * (2 * (2 ^ (q.H + 1) - 1)) := by
  obtain ⟨cap, inv⟩ := denseOp38_cumulative38 hn hN hH hE hok hP good hQ ha
  refine MemSpec.mono (denseOp38M_spec hn ht hg hb hH inp hok hP good mem rep bud cap) ?_
  rintro k m' ⟨cD', cC', -, -, -, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨hs', pot⟩ := denseOp38M_realPotential_le b q A B st hok hP good hs h9
  exact ⟨cD', cC', h4, h5, hs', h6, inv, h7, h8, pot⟩

end Machine

public theorem sum570_le {ι : Type*} (S : Finset ι) (N : ι → ℕ) {n : ℕ} (hN : ∀ i ∈ S, N i ≤ n) :
    ∑ i ∈ S, 570 * N i ≤ 570 * n * S.card := by
  calc ∑ i ∈ S, 570 * N i ≤ ∑ _i ∈ S, 570 * n := sum_le_sum fun i hi ↦ by
        have := hN i hi; omega
    _ = 570 * n * S.card := by rw [sum_const, smul_eq_mul]; ring

section Dense
open BeyondImp036Partition
variable {n : ℕ}

public theorem denseN_round_le38 (L : StaticData74 n) {D : ℕ} (hD : 0 < D) (σ : ℕ)
    (S : Fin σ → Finset (Fin L.G)) (hS : ∀ t, S t ⊆ denseGroups L D)
    (N : Fin σ → Fin L.G → ℕ) (hN : ∀ t, ∀ g ∈ S t, N t g ≤ n) :
    ∑ t : Fin σ, ∑ g ∈ S t, 570 * N t g ≤ 570 * σ * n * D ^ 2 := by
  have hd := (card_denseGroups_lt L hD).le
  calc ∑ t : Fin σ, ∑ g ∈ S t, 570 * N t g ≤ ∑ _t : Fin σ, 570 * n * D ^ 2 :=
        sum_le_sum fun t _ ↦ (sum570_le (S t) (N t) (hN t)).trans
          (Nat.mul_le_mul_left _ ((card_le_card (hS t)).trans hd))
    _ = 570 * σ * n * D ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring

public theorem denseN_owned_round_le38 {point : Fin n → ℝ × ℝ} {Δ : ℕ} (L : StaticData74 n)
    (hv : L.Valid point Δ) {D : ℕ} (hD : 0 < D) (σ : ℕ)
    (S : Fin σ → Fin L.count → Finset (Fin L.G))
    (hS : ∀ t p, S t p ⊆ (q5PieceGroups L p).filter (DenseGrp L D))
    (N : Fin σ → Fin L.count → Fin L.G → ℕ) (hN : ∀ t p, ∀ g ∈ S t p, N t p g ≤ n) :
    ∑ t : Fin σ, ∑ p : Fin L.count, ∑ g ∈ S t p, 570 * N t p g ≤ 570 * σ * n * D ^ 2 := by
  have own := (BeyondImp036Type.denseOwned36_global L hv hD).le
  have perT : ∀ t : Fin σ, ∑ p : Fin L.count, ∑ g ∈ S t p, 570 * N t p g ≤ 570 * n * D ^ 2 := by
    intro t
    calc ∑ p : Fin L.count, ∑ g ∈ S t p, 570 * N t p g
          ≤ ∑ p : Fin L.count, 570 * n * BeyondImp036Type.denseOwned36 L D p :=
          sum_le_sum fun p _ ↦ (sum570_le (S t p) (N t p) (hN t p)).trans
            (Nat.mul_le_mul_left _ (card_le_card (hS t p)))
      _ = 570 * n * ∑ p : Fin L.count, BeyondImp036Type.denseOwned36 L D p := by rw [mul_sum]
      _ ≤ 570 * n * D ^ 2 := Nat.mul_le_mul_left _ own
  calc _ ≤ ∑ _t : Fin σ, 570 * n * D ^ 2 := sum_le_sum fun t _ ↦ perT t
    _ = 570 * σ * n * D ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring

end Dense

public theorem denseN_rounds_le38 {σ n D r : ℕ} (X : ℕ → ℕ) (hr : r ≤ 5 * D)
    (hX : ∀ i < r, X i ≤ 570 * σ * n * D ^ 2) :
    ∑ i ∈ range r, X i ≤ 2850 * σ * n * D ^ 3 := by
  calc ∑ i ∈ range r, X i ≤ ∑ _i ∈ range r, 570 * σ * n * D ^ 2 :=
        sum_le_sum fun i hi ↦ hX i (mem_range.1 hi)
    _ = r * (570 * σ * n * D ^ 2) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ (5 * D) * (570 * σ * n * D ^ 2) := Nat.mul_le_mul_right _ hr
    _ = 2850 * σ * n * D ^ 3 := by ring

public theorem clog34 : Nat.clog 2 34 = 6 := by
  have h1 : Nat.clog 2 34 ≤ 6 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num)
  have h2 : ¬ Nat.clog 2 34 ≤ 5 := fun h ↦ by
    have := (Nat.clog_le_iff_le_pow (by norm_num)).1 h; norm_num at this
  omega

public theorem capacity_demo38 :
    (denseOp38 req1 PState.empty).workA + (denseOp38 req1 PState.empty).workB +
        (denseOp38 req1 PState.empty).workOr ≤ visitBound38 (zz38 32) req1.H ∧
      zz38 32 = 64 ∧ visitBound38 64 2 = 90048 ∧
      3 * req1.N + 2 + (req1.N + 1) * 2 ^ req1.H + (req1.N + 2) ≤ stride38 32 := by
  have hz : zz38 32 = 64 := by unfold zz38; rw [clog34]; norm_num
  have hH : req1.H ≤ Nat.clog 2 (32 + 2) := by rw [clog34]; decide
  have hN : req1.N ≤ zz38 32 := by rw [hz]; decide
  have hP : ∀ c ∈ req1.ordU, (⟨A1 c, B1 c⟩ : Call) ∈ P12 := fun c hc ↦
    List.mem_append_left _ (List.mem_map_of_mem (f := fun c ↦ (⟨A1 c, B1 c⟩ : Call)) hc)
  refine ⟨denseOp38_capacity_work_le (P := P12) hN hH (by rw [hz]; decide) req1_ok hP
    (PState.empty_good _), hz,
    by decide, opHeaderFit38 (by norm_num) hN hH⟩

end BeyondImp038Capacity

#print axioms BeyondImp038Capacity.orRec_cnt_succ_le38
#print axioms BeyondImp038Capacity.orRec_cnt_le_full_tree38
#print axioms BeyondImp038Capacity.orRun38_cnt_le38
#print axioms BeyondImp038Capacity.denseOp38_workOr_le38
#print axioms BeyondImp038Capacity.denseOp38_work3_le38
#print axioms BeyondImp038Capacity.capArith38
#print axioms BeyondImp038Capacity.denseOp38_capacity_work_le
#print axioms BeyondImp038Capacity.denseOp38_capacity_work_le_n
#print axioms BeyondImp038Capacity.nsLife38_step
#print axioms BeyondImp038Capacity.nsLife38_cap
#print axioms BeyondImp038Capacity.nsLife38_cap_delta
#print axioms BeyondImp038Capacity.denseOp38_cumulative38
#print axioms BeyondImp038Capacity.opHeaderFit38
#print axioms BeyondImp038Capacity.opIn38_fit38
#print axioms BeyondImp038Capacity.descRegion38_low
#print axioms BeyondImp038Capacity.denseOp38_cost_cache_le38
#print axioms BeyondImp038Capacity.potential_shift38
#print axioms BeyondImp038Capacity.denseOp38M_realPotential_le
#print axioms BeyondImp038Capacity.denseOp38M_realPotential_le_n
#print axioms BeyondImp038Capacity.opBase38_poly38
#print axioms BeyondImp038Capacity.denseOp38M_realPotential_poly
#print axioms BeyondImp038Capacity.denseOp38M_capacity_potential
#print axioms BeyondImp038Capacity.denseN_round_le38
#print axioms BeyondImp038Capacity.denseN_owned_round_le38
#print axioms BeyondImp038Capacity.denseN_rounds_le38
#print axioms BeyondImp038Capacity.clog34
#print axioms BeyondImp038Capacity.capacity_demo38
