/-
  ヘッドのまわりを覚えた細分と、証明書からの非万能性（T32）。**手書き**。

  表 U（記号は 0 と σ）の状態に「ヘッドのまわりの分かっているセル」を覚えさせた表 U' を考える。U' の状態（節点）は
  （U の状態, 左に続けて分かっているセル, ヘッドの下のセル（分かっていれば）, 右に続けて分かっているセル）に名前（自然数）を
  付けたもので、U の状態 q そのものの名前 q は「何も分かっていない」節点 (q, [], none, []) を指す。
  U' の規則は U の規則と同じ記号を読み書きし同じ向きに動く。行き先の節点は、1 歩後に分かっているはずのセル
  （`nxt`）の一部を忘れたもの（`weaker`）であればよい。覚えた中身と食い違う記号には何の規則を置いてもよい
  （実際の実行では読まれないので）。

    * `sim_zrun`    : 対応する ID（テープが同じで、U' の状態が指す節点の覚えた中身がテープと合う）からは、どの歩数 n でも
      「n 歩目までに止まっている」が U と U' で一致する
    * `sim_halts`   : したがって、止まるかどうかが一致する
    * `not_isUTMStrict_of_refine` : U' の停止が 2 記号の ID の上で判定できれば、U は `IsUTMStrict` の意味で万能でない
    * `no_URTMStrict_cert` : U' が `Strata.decOn_strata` の仮定（止まらない塊と、層ごとの片側のポテンシャル）を満たすことを
      有限の表（節点の表・順位・ポテンシャル・層ごとの向き）で与えた形。仮定はどれも決定可能で、具体的な機械では
      カーネルの評価（`decide +kernel`）で確かめられる

  状態数・可逆性は問わない。範囲: 一般定理は表についての全称。どの機械に証明書があるかは計算（`tools/lb42`）で、
  Lean の主張ではない。仮定が空虚でないことの例は `RefineExamples.lean`（3 台）。
-/
import URTMMeta.Strata

namespace URTM.Refine
open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Strata

/-! ## 1. 覚えたセルとテープの一致 -/

/-- 列 m の各要素が、列 l の同じ位置の要素（列の外は 0）と一致する。 -/
def Agree (m l : List Nat) : Prop := ∀ i, i < m.length → l.getD i 0 = m.getD i 0

theorem agree_nil (l : List Nat) : Agree [] l := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem agree_cons {m l : List Nat} (t : Nat) (h : Agree m l) : Agree (t :: m) (t :: l) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    rw [List.getD_cons_succ, List.getD_cons_succ]
    exact h i (by simp only [List.length_cons] at hi; omega)

theorem tail_getD (l : List Nat) (i : Nat) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  cases l with
  | nil => rfl
  | cons a l => rw [List.tail_cons, List.getD_cons_succ]

theorem agree_tail {m l : List Nat} (h : Agree m l) : Agree m.tail l.tail := by
  intro i hi
  rw [tail_getD, tail_getD]
  exact h (i + 1) (by rw [List.length_tail] at hi; omega)

theorem headD_eq_getD (l : List Nat) : l.headD 0 = l.getD 0 0 := by
  cases l <;> rfl

theorem agree_head {m l : List Nat} (h : Agree m l) {a : Nat} (ha : m.head? = some a) :
    l.headD 0 = a := by
  cases m with
  | nil => simp at ha
  | cons b m =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rw [headD_eq_getD]
    exact h 0 (by simp)

/-- 先頭部分列かどうか（Bool）。 -/
def pre : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: m', b :: m => a == b && pre m' m

theorem agree_pre : ∀ (m' m l : List Nat), pre m' m = true → Agree m l → Agree m' l := by
  intro m'
  induction m' with
  | nil => intro m l _ _; exact agree_nil l
  | cons a m' ih =>
    intro m l hp h
    cases m with
    | nil => simp [pre] at hp
    | cons b m =>
      simp only [pre, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨hab, hp'⟩ := hp
      subst hab
      have ht : Agree m' l.tail := ih m l.tail hp' (agree_tail h)
      intro i hi
      cases i with
      | zero => exact h 0 (by simp)
      | succ i =>
        rw [List.getD_cons_succ, ← tail_getD]
        exact ht i (by simp only [List.length_cons] at hi; omega)

/-! ## 2. 節点 -/

/-- 節点: U の状態と、ヘッドのまわりの分かっているセル。`mL` は左隣から左へ、`mR` は右隣から右へ続けて分かっている
    セルの中身、`c` はヘッドの下のセル（分かっていれば）。 -/
structure Node where
  q : Nat
  mL : List Nat
  c : Option Nat
  mR : List Nat
  deriving DecidableEq, Repr

/-- 規則 r で 1 歩動いた後に分かっているセル。 -/
def nxt (r : Quint) (v : Node) : Node :=
  match r.d with
  | .L => ⟨r.q, v.mL.tail, v.mL.head?, r.t :: v.mR⟩
  | .Z => ⟨r.q, v.mL, some r.t, v.mR⟩
  | .R => ⟨r.q, r.t :: v.mL, v.mR.head?, v.mR.tail⟩

/-- a は b の一部を忘れた節点。 -/
def weaker (a b : Node) : Bool :=
  a.q == b.q && pre a.mL b.mL && (a.c == none || a.c == b.c) && pre a.mR b.mR

/-- 節点の覚えた中身が zipper のテープ (L, R) と合っている。 -/
def Mem (v : Node) (L R : List Nat) : Prop :=
  Agree v.mL L ∧ Agree v.mR R.tail ∧ ∀ a, v.c = some a → R.headD 0 = a

theorem nxt_q (r : Quint) (v : Node) : (nxt r v).q = r.q := by
  unfold nxt
  cases r.d <;> rfl

theorem mem_nxt {v : Node} {L R : List Nat} (h : Mem v L R) (r : Quint) (st : Nat) :
    Mem (nxt r v) (mv (rhs r) (st, L, R)).2.1 (mv (rhs r) (st, L, R)).2.2 := by
  obtain ⟨hL, hR, hc⟩ := h
  cases hdr : r.d with
  | L =>
    have hn : nxt r v = ⟨r.q, v.mL.tail, v.mL.head?, r.t :: v.mR⟩ := by simp [nxt, hdr]
    rw [mv_L hdr, hn]
    exact ⟨agree_tail hL, agree_cons r.t hR, fun a ha => agree_head hL ha⟩
  | Z =>
    have hn : nxt r v = ⟨r.q, v.mL, some r.t, v.mR⟩ := by simp [nxt, hdr]
    rw [mv_Z hdr, hn]
    exact ⟨hL, hR, fun a ha => (Option.some.inj ha)⟩
  | R =>
    have hn : nxt r v = ⟨r.q, r.t :: v.mL, v.mR.head?, v.mR.tail⟩ := by simp [nxt, hdr]
    rw [mv_R hdr, hn]
    exact ⟨agree_cons r.t hL, agree_tail hR, fun a ha => agree_head hR ha⟩

theorem mem_weaker {a b : Node} (hw : weaker a b = true) {L R : List Nat} (h : Mem b L R) :
    a.q = b.q ∧ Mem a L R := by
  unfold weaker at hw
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨⟨hq, hl⟩, hc⟩, hr⟩ := hw
  refine ⟨hq, agree_pre _ _ _ hl h.1, agree_pre _ _ _ hr h.2.1, fun x hx => ?_⟩
  rcases hc with hc | hc
  · rw [hc] at hx; exact absurd hx (by simp)
  · exact h.2.2 x (by rw [← hc]; exact hx)

/-! ## 3. 証明書の検査 -/

/-- 節点 p（名前と中身）で記号 s を読むときの検査: U に規則 r があれば、U' の同じ名前に同じ読み書き・同じ向きの
    規則があり、その行き先は `nxt r` の一部を忘れた節点。U に規則が無ければ U' にも無い。 -/
def stepOk (U U' : List Quint) (N : List (Nat × Node)) (p : Nat × Node) (s : Nat) : Bool :=
  match find? U p.2.q s with
  | some r => N.any fun p' => weaker p'.2 (nxt r p.2) &&
      decide (find? U' p.1 s = some ⟨p.1, s, r.t, r.d, p'.1⟩)
  | none => (find? U' p.1 s).isNone

/-- 証明書の検査: どの節点でも、覚えた中身と食い違わない記号 s ∈ {0, σ} について `stepOk`。 -/
def certOk (σ : Nat) (U U' : List Quint) (N : List (Nat × Node)) : Bool :=
  N.all fun p => [0, σ].all fun s => !(p.2.c == none || p.2.c == some s) || stepOk U U' N p s

theorem stepOk_none {U U' : List Quint} {N : List (Nat × Node)} {p : Nat × Node} {s : Nat}
    (hf : find? U p.2.q s = none) (h : stepOk U U' N p s = true) : find? U' p.1 s = none := by
  unfold stepOk at h
  rw [hf] at h
  simpa using h

theorem stepOk_some {U U' : List Quint} {N : List (Nat × Node)} {p : Nat × Node} {s : Nat}
    {r : Quint} (hf : find? U p.2.q s = some r) (h : stepOk U U' N p s = true) :
    ∃ p' ∈ N, weaker p'.2 (nxt r p.2) = true ∧
      find? U' p.1 s = some ⟨p.1, s, r.t, r.d, p'.1⟩ := by
  unfold stepOk at h
  rw [hf] at h
  obtain ⟨p', hp', hh⟩ := List.any_eq_true.mp h
  have hh' : (weaker p'.2 (nxt r p.2) &&
      decide (find? U' p.1 s = some ⟨p.1, s, r.t, r.d, p'.1⟩)) = true := hh
  rw [Bool.and_eq_true] at hh'
  exact ⟨p', hp', hh'.1, of_decide_eq_true hh'.2⟩

theorem certOk_step {σ : Nat} {U U' : List Quint} {N : List (Nat × Node)}
    (hcert : certOk σ U U' N = true) {p : Nat × Node} (hp : p ∈ N) {s : Nat}
    (hs : s = 0 ∨ s = σ) (hc : p.2.c = none ∨ p.2.c = some s) : stepOk U U' N p s = true := by
  unfold certOk at hcert
  have h1 := List.all_eq_true.mp hcert p hp
  have hmem : s ∈ [0, σ] := by rcases hs with h | h <;> simp [h]
  have h2 := List.all_eq_true.mp h1 s hmem
  have h3 : (!(p.2.c == none || p.2.c == some s) || stepOk U U' N p s) = true := h2
  rcases hc with h | h
  · simpa [h] using h3
  · simpa [h] using h3

/-! ## 4. 並走 -/

/-- U の ID zU と U' の ID zV が対応する: テープが同じで、zV の状態が名前の節点が zU の状態を持ち、覚えた中身が
    テープと合っている。 -/
def Sim (N : List (Nat × Node)) (zU zV : ZID) : Prop :=
  zV.2 = zU.2 ∧ ∃ v, (zV.1, v) ∈ N ∧ v.q = zU.1 ∧ Mem v zU.2.1 zU.2.2

theorem mv_snd (o o' : Nat × Nat × Nat) (z z' : ZID) (h1 : o.1 = o'.1) (h2 : o.2.1 = o'.2.1)
    (hz : z.2 = z'.2) : (mv o z).2 = (mv o' z').2 := by
  unfold mv
  rw [h1, h2, hz]
  split_ifs <;> rfl

theorem sim_step {σ : Nat} {U U' : List Quint} {N : List (Nat × Node)}
    (hcert : certOk σ U U' N = true) {zU zV : ZID} (hS : Sim N zU zV) (hz : Sym2 σ zU) :
    (zstep U zU = none → zstep U' zV = none) ∧
    (∀ zU', zstep U zU = some zU' → ∃ zV', zstep U' zV = some zV' ∧ Sim N zU' zV') := by
  obtain ⟨q, L, R⟩ := zU
  obtain ⟨id, L', R'⟩ := zV
  obtain ⟨htape, v, hv, hq, hmem⟩ := hS
  have e1 : L' = L := congrArg Prod.fst htape
  have e2 : R' = R := congrArg Prod.snd htape
  subst e1
  subst e2
  have hq' : v.q = q := hq
  have hmem' : Mem v L' R' := hmem
  have hs2 : R'.headD 0 = 0 ∨ R'.headD 0 = σ := sym2_head hz
  have hc : v.c = none ∨ v.c = some (R'.headD 0) := by
    cases hvc : v.c with
    | none => exact Or.inl rfl
    | some a => right; rw [hmem'.2.2 a hvc]
  have hok : stepOk U U' N (id, v) (R'.headD 0) = true := certOk_step hcert hv hs2 hc
  have hzU : zstep U (q, L', R') = (find? U q (R'.headD 0)).map (fun r => mv (rhs r) (q, L', R')) :=
    zstep_eq U (q, L', R')
  have hzV : zstep U' (id, L', R') =
      (find? U' id (R'.headD 0)).map (fun r => mv (rhs r) (id, L', R')) := zstep_eq U' (id, L', R')
  cases hf : find? U q (R'.headD 0) with
  | none =>
    have hf' : find? U (id, v).2.q (R'.headD 0) = none := by
      show find? U v.q (R'.headD 0) = none
      rw [hq']; exact hf
    have hn : find? U' id (R'.headD 0) = none := stepOk_none hf' hok
    refine ⟨fun _ => by rw [hzV, hn]; rfl, fun zU' h => ?_⟩
    rw [hzU, hf] at h
    simp at h
  | some r =>
    have hf' : find? U (id, v).2.q (R'.headD 0) = some r := by
      show find? U v.q (R'.headD 0) = some r
      rw [hq']; exact hf
    obtain ⟨p', hp', hw, hfind⟩ := stepOk_some hf' hok
    have hfind' : find? U' id (R'.headD 0) = some ⟨id, R'.headD 0, r.t, r.d, p'.1⟩ := hfind
    refine ⟨fun h => ?_, fun zU' h => ?_⟩
    · rw [hzU, hf] at h
      simp at h
    · rw [hzU, hf] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      refine ⟨mv (rhs ⟨id, R'.headD 0, r.t, r.d, p'.1⟩) (id, L', R'), ?_, ?_, ?_⟩
      · rw [hzV, hfind']; rfl
      · exact mv_snd _ _ _ _ rfl rfl rfl
      · have hm := mem_nxt hmem' r q
        obtain ⟨hq2, hm2⟩ := mem_weaker hw hm
        refine ⟨p'.2, ?_, ?_, hm2⟩
        · rw [mv_st]; exact hp'
        · rw [mv_st, hq2]; exact nxt_q r v

theorem sim_zrun {σ : Nat} {U U' : List Quint} {N : List (Nat × Node)}
    (hcert : certOk σ U U' N = true) (ht : ∀ r ∈ U, r.t = 0 ∨ r.t = σ) :
    ∀ n (zU zV : ZID), Sim N zU zV → Sym2 σ zU → (zrun U n zU = none ↔ zrun U' n zV = none) := by
  intro n
  induction n with
  | zero => intro zU zV _ _; simp [zrun]
  | succ n ih =>
    intro zU zV hS hz
    obtain ⟨h0, h1⟩ := sim_step hcert hS hz
    cases hU : zstep U zU with
    | none => simp [zrun, hU, h0 hU]
    | some zU' =>
      obtain ⟨zV', hV, hS'⟩ := h1 zU' hU
      simp only [zrun, hU, hV]
      exact ih zU' zV' hS' (zstep_sym2 ht hz hU)

/-- 対応する ID からは、U と U' は同じ歩数で止まる。 -/
theorem sim_halts {σ : Nat} {U U' : List Quint} {N : List (Nat × Node)}
    (hcert : certOk σ U U' N = true) (ht : ∀ r ∈ U, r.t = 0 ∨ r.t = σ) {zU zV : ZID}
    (hS : Sim N zU zV) (hz : Sym2 σ zU) : ZHalts U zU ↔ ZHalts U' zV :=
  exists_congr fun n => sim_zrun hcert ht n zU zV hS hz

theorem sim_init {N : List (Nat × Node)} {z : ZID} (h : (z.1, (⟨z.1, [], none, []⟩ : Node)) ∈ N) :
    Sim N z z :=
  ⟨rfl, ⟨z.1, [], none, []⟩, h, rfl, agree_nil _, agree_nil _, fun _ ha => absurd ha (by simp)⟩

/-! ## 5. 非万能性 -/

/-- 符号の列に現れる記号は、その符号を位置 0 に置いた ID のテープのどこかに現れる
    （`Lower42Three.exists_tape_of_mem_code` と同じ。あちらは (3,2) の全数検査に依存するので証明し直した）。 -/
theorem exists_tape_of_mem {z : ZID} {a : ℕ} (ha : a ∈ z.2.1 ++ z.2.2) :
    ∃ x, (toID 0 z).tape x = a := by
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    refine ⟨-1 - (i : ℤ), ?_⟩
    have hx : ¬ ((0 : ℤ) ≤ -1 - (i : ℤ)) := by omega
    have hi' : ((0 : ℤ) - 1 - (-1 - (i : ℤ))).toNat = i := by omega
    simp only [toID, if_neg hx, hi', List.getD_eq_getElem _ _ hi]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    refine ⟨(i : ℤ), ?_⟩
    have hx : (0 : ℤ) ≤ (i : ℤ) := by omega
    have hi' : ((i : ℤ) - 0).toNat = i := by omega
    simp only [toID, if_pos hx, hi', List.getD_eq_getElem _ _ hi]

/-- **細分の停止が判定できる表は万能でない**: 決定的な表 U（記号は 0 と σ）に、証明書の検査 `certOk` を通る細分 U' と
    節点の表 N があり、U' の停止が 2 記号の ID の上で判定できれば、U は `IsUTMStrict` の意味で万能でない。 -/
theorem not_isUTMStrict_of_refine {U U' : List Quint} {N : List (Nat × Node)} {σ : Nat}
    (hdet : Deterministic U) (sym : ∀ r ∈ U, (r.s = 0 ∨ r.s = σ) ∧ (r.t = 0 ∨ r.t = σ))
    (hinit : ∀ q ∈ states U, (q, (⟨q, [], none, []⟩ : Node)) ∈ N)
    (hcert : certOk σ U U' N = true) (hdec : DecOn σ U') : ¬ IsUTMStrict U := by
  obtain ⟨f, hf, hfe⟩ := hdec
  apply not_isUTMStrict_of_halting_decidable_on
  refine ⟨f, hf, fun z hz => ?_⟩
  have hbin : Sym2 σ z := by
    intro a ha
    obtain ⟨x, hx⟩ := exists_tape_of_mem ha
    rcases hz.2.2 x with h0 | hs
    · rw [hx] at h0
      exact Or.inl h0
    · rw [hx] at hs
      simp only [symbols] at hs
      obtain ⟨r, hr, hrs⟩ := List.mem_flatMap.mp hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs
      rcases hrs with h | h
      · exact (sym r hr).1.imp (fun e => h.trans e) (fun e => h.trans e)
      · exact (sym r hr).2.imp (fun e => h.trans e) (fun e => h.trans e)
  have hst : z.1 ∈ states U := hz.2.1
  rw [halts_toID_iff hdet 0,
    sim_halts hcert (fun r hr => (sym r hr).2) (sim_init (hinit z.1 hst)) hbin]
  exact hfe z hbin

instance (T : List Quint) : Decidable (Deterministic T) := by
  unfold Deterministic; infer_instance

instance (T : List Quint) : Decidable (Reversible T) := by
  unfold Reversible; infer_instance

/-- 有限の表で与えた関数（表に無ければ 0）。 -/
def lk (l : List (Nat × Nat)) (q : Nat) : Nat := (l.lookup q).getD 0

def lkz (l : List (Nat × Int)) (q : Nat) : Int := (l.lookup q).getD 0

/-- **証明書からの非万能性**: 決定的な表 U（記号は 0 と σ ≠ 0）に、次のものがあれば、U は `IsUTMStrict` の意味で
    万能でない。細分 U' と節点の表 N（`certOk`）、U' の止まらない塊 `imm`（閉じていて、0 と σ の両方に規則がある）、
    `imm` に入らない規則が上げない順位 `rk`（`sgn.length` 未満）、順位が同じ規則が満たす片側のポテンシャル `pot`
    （向きは層ごとに `sgn` で決める。`true` が右向き）。仮定はどれも決定可能。 -/
theorem no_URTMStrict_cert {U U' : List Quint} {N : List (Nat × Node)} {σ : Nat} (hσ : σ ≠ 0)
    {imm : List Nat} {rk : List (Nat × Nat)} {pot : List (Nat × Int)} {sgn : List Bool}
    (hdet : Deterministic U) (sym : ∀ r ∈ U, (r.s = 0 ∨ r.s = σ) ∧ (r.t = 0 ∨ r.t = σ))
    (hinit : ∀ q ∈ states U, (q, (⟨q, [], none, []⟩ : Node)) ∈ N)
    (hcert : certOk σ U U' N = true)
    (hdet' : Deterministic U') (ht' : ∀ r ∈ U', r.t = 0 ∨ r.t = σ)
    (hcl : ∀ r ∈ U', r.p ∈ imm → r.q ∈ imm)
    (htot : ∀ q ∈ imm, (find? U' q 0).isSome = true ∧ (find? U' q σ).isSome = true)
    (hrk : ∀ r ∈ U', r.q ∉ imm → lk rk r.q ≤ lk rk r.p ∧ lk rk r.p < sgn.length)
    (hpot : ∀ r ∈ U', r.q ∉ imm → lk rk r.p = lk rk r.q →
      (if sgn.getD (lk rk r.p) true = true then lkz pot r.q ≤ lkz pot r.p + shift r.d
       else lkz pot r.q ≤ lkz pot r.p - shift r.d)) : ¬ IsUTMStrict U := by
  apply not_isUTMStrict_of_refine hdet sym hinit hcert
  have nmem : ∀ q, decide (q ∈ imm) = false → q ∉ imm := fun q h => of_decide_eq_false h
  refine decOn_strata hσ (PI := fun q => decide (q ∈ imm)) (ρ := lk rk) (n := sgn.length) hdet' ht'
    (fun r hr hp => decide_eq_true (hcl r hr (of_decide_eq_true hp)))
    (fun q hq => htot q (of_decide_eq_true hq))
    (fun r hr hq => (hrk r hr (nmem _ hq)).1) (fun r hr hq => (hrk r hr (nmem _ hq)).2) ?_
  intro k _
  refine ⟨lkz pot, ?_⟩
  have hout : ∀ r ∈ blockOut U' (fun q => decide (q ∈ imm)), r ∈ U' ∧ r.q ∉ imm := by
    intro r hr
    obtain ⟨hV, hq⟩ := List.mem_filter.mp hr
    exact ⟨hV, by simpa using hq⟩
  cases hs : sgn.getD k true with
  | true =>
    left
    intro r hr hp hq
    have h := hpot r (hout r hr).1 (hout r hr).2 (hp.trans hq.symm)
    rw [hp, hs, if_pos rfl] at h
    exact h
  | false =>
    right
    intro r hr hp hq
    have h := hpot r (hout r hr).1 (hout r hr).2 (hp.trans hq.symm)
    rw [hp, hs, if_neg Bool.false_ne_true] at h
    exact h

#print axioms sim_halts
#print axioms not_isUTMStrict_of_refine
#print axioms no_URTMStrict_cert

end URTM.Refine
